import Langlands.Representation.Induction.SmoothModuleTransport
import Langlands.Representation.Jacquet.Coinvariants

/-! # Transport of induction–Jacquet terms by evaluation on representatives -/

noncomputable section
namespace Langlands.Aubert

universe uG uH uV uW uX uY uC uD

variable {G : Type uG} {H : Type uH} [Group G] [Group H]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H] [IsTopologicalGroup H]
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {X : Type uX} [AddCommGroup X] [Module ℂ X]
    {Y : Type uY} [AddCommGroup Y] [Module ℂ Y]

/-- A realization of a term as smooth sections with values in ordinary coinvariants.
The coefficient action is specified directly on the image of each representative. -/
structure SectionModel (ρ : Representation ℂ G V) (τ : Representation ℂ G X) where
  P : Subgroup G
  U : Subgroup G
  C : Type uC
  [add : AddCommGroup C]
  [mod : Module ℂ C]
  σ : Representation ℂ P C
  quotient : Jacquet.Coinvariants ρ U ≃ₗ[ℂ] C
  covariant : ∀ p : P, ∀ v, σ p (quotient (Jacquet.mk ρ U v)) =
    quotient (Jacquet.mk ρ U (ρ (p : G) v))
  sections : τ.Equiv (Induction.smoothInduced P σ)

attribute [instance] SectionModel.add SectionModel.mod

namespace SectionModel

variable {ρ : Representation ℂ G V} {τ : Representation ℂ G X}
    {ρ' : Representation ℂ H W} {τ' : Representation ℂ H Y}
    (S : SectionModel.{uG,uV,uX,uC} ρ τ) (T : SectionModel.{uH,uW,uY,uD} ρ' τ')

/-- The coefficient vector represented by `v`. -/
def proj : V →ₗ[ℂ] S.C := S.quotient.toLinearMap.comp (Jacquet.mk ρ S.U)

theorem proj_surjective : Function.Surjective S.proj :=
  S.quotient.surjective.comp (Jacquet.mk_surjective ρ S.U)

theorem action_proj (p : S.P) (v : V) : S.σ p (S.proj v) = S.proj (ρ (p : G) v) :=
  S.covariant p v

/-- Pointwise evaluation in the chosen section model. -/
def eval (x : X) (g : G) : S.C := Induction.eval S.P S.σ (S.sections x) g

theorem ext {x y : X} (h : ∀ g, S.eval x g = S.eval y g) : x = y :=
  S.sections.injective (Subtype.ext (Subtype.ext (funext h)))

variable (θ : H ≃ₜ* G) (b : W ≃ₗ[ℂ] V)
    (hb : ∀ h w, b (ρ' h w) = ρ (θ h) (b w))
    (hP : ∀ h, h ∈ T.P ↔ θ h ∈ S.P) (hU : ∀ h, h ∈ T.U ↔ θ h ∈ S.U)

private def forward (hb : ∀ h w, b (ρ' h w) = ρ (θ h) (b w))
    (hU : ∀ h, h ∈ T.U ↔ θ h ∈ S.U) : T.C →ₗ[ℂ] S.C :=
  (Jacquet.lift ρ' T.U (S.proj.comp b.toLinearMap) (by
    intro u
    apply LinearMap.ext
    intro w
    change S.proj (b (ρ' (u : H) w)) = S.proj (b w)
    rw [hb]
    exact congrArg S.quotient (Jacquet.mk_apply_subgroup ρ S.U
      ⟨θ u, (hU u).mp u.property⟩ (b w)))).comp T.quotient.symm.toLinearMap

include hb hU in
private theorem forward_proj (w : W) : S.forward T θ b hb hU (T.proj w) = S.proj (b w) := by
  unfold forward
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    show T.proj w = T.quotient (Jacquet.mk ρ' T.U w) from rfl, LinearEquiv.symm_apply_apply]
  rfl

/-- Transport between coefficient spaces along the representation equivalence. -/
def coefficientEquiv (hb : ∀ h w, b (ρ' h w) = ρ (θ h) (b w))
    (hU : ∀ h, h ∈ T.U ↔ θ h ∈ S.U) : T.C ≃ₗ[ℂ] S.C := by
  have hb' : ∀ g v, b.symm (ρ g v) = ρ' (θ.symm g) (b.symm v) := by
    intro g v
    apply b.injective
    rw [b.apply_symm_apply, hb, θ.apply_symm_apply, b.apply_symm_apply]
  have hU' : ∀ g, g ∈ S.U ↔ θ.symm g ∈ T.U := fun g => by rw [hU, θ.apply_symm_apply]
  refine LinearEquiv.ofLinearMap (S.forward T θ b hb hU) (T.forward S θ.symm b.symm hb' hU') ?_ ?_
  · apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := S.proj_surjective x
    rw [LinearMap.comp_apply, forward_proj, forward_proj, b.apply_symm_apply, LinearMap.id_apply]
  · apply LinearMap.ext
    intro y
    obtain ⟨w,rfl⟩ := T.proj_surjective y
    rw [LinearMap.comp_apply, forward_proj, forward_proj, b.symm_apply_apply, LinearMap.id_apply]

include hb hU in
theorem coefficientEquiv_proj (w : W) :
    S.coefficientEquiv T θ b hb hU (T.proj w) = S.proj (b w) := S.forward_proj T θ b hb hU w

include hb hP hU in
private theorem coefficientEquiv_action (q : T.P) (c : T.C) :
    S.σ (ClosedSemidirect.transportSubgroupEquiv θ hP q) (S.coefficientEquiv T θ b hb hU c) =
      S.coefficientEquiv T θ b hb hU (T.σ q c) := by
  obtain ⟨w,rfl⟩ := T.proj_surjective c
  rw [coefficientEquiv_proj, action_proj, action_proj, coefficientEquiv_proj, hb]
  rfl

/-- Reindex the functions along `θ` and transport their values on coinvariants. -/
def compare (hb : ∀ h w, b (ρ' h w) = ρ (θ h) (b w))
    (hP : ∀ h, h ∈ T.P ↔ θ h ∈ S.P) (hU : ∀ h, h ∈ T.U ↔ θ h ∈ S.U) :
    Representation.Equiv (τ.comp θ.toMonoidHom) τ' :=
  let e : Representation.Equiv (τ.comp θ.toMonoidHom)
      ((Induction.smoothInduced S.P S.σ).comp θ.toMonoidHom) :=
    { toLinearEquiv := S.sections.toLinearEquiv
      isIntertwining' h := S.sections.isIntertwining' (θ h) }
  (e.trans (Induction.transportSmoothInducedEquiv θ
    (ClosedSemidirect.transportSubgroupEquiv θ hP).toMulEquiv
    (S.coefficientEquiv T θ b hb hU) (fun _ => rfl)
    (S.coefficientEquiv_action T θ b hb hP hU))).trans T.sections.symm

include hb hP hU in
theorem compare_eval_proj {x : X} {h : H} {w : W} (hx : S.eval x (θ h) = S.proj (b w)) :
    T.eval (S.compare T θ b hb hP hU x) h = T.proj w := by
  let f := Induction.transportSmoothInducedEquiv θ
    (ClosedSemidirect.transportSubgroupEquiv θ hP).toMulEquiv
    (S.coefficientEquiv T θ b hb hU) (fun _ => rfl)
    (S.coefficientEquiv_action T θ b hb hP hU)
  change Induction.eval T.P T.σ (T.sections.toLinearEquiv
    (T.sections.toLinearEquiv.symm (f (S.sections x)))) h = _
  rw [LinearEquiv.apply_symm_apply]
  change (S.coefficientEquiv T θ b hb hU).symm (S.eval x (θ h)) = T.proj w
  rw [hx, ← S.coefficientEquiv_proj T θ b hb hU, LinearEquiv.symm_apply_apply]

end SectionModel
end Langlands.Aubert
