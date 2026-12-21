import Langlands.Endoscopy.TwistedAubert.WeylTrace
import Langlands.Representation.Filtration.SubsingletonProof

/-! # Paired quotient actions from enlarged evaluation domains -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert

universe u v
variable {G : Type u} [Group G] {R : Rep.{v} ℂ G} {k : ℕ}
  {s : ObjectRepFiltration R k} {T : Module.End ℂ R}

/-- The evaluation extends the ordinary quotient projection from the upper step.
Only the enlarged domains and the kernels of their evaluations must be exchanged. -/
structure QuotientDomains (s : ObjectRepFiltration R k) (T : Module.End ℂ R) where
  domain : Fin k → Submodule ℂ R
  upper : ∀ i, (s.subrepresentation i.succ).toSubmodule ≤ domain i
  ev : ∀ i, domain i →ₗ[ℂ] s.gradedRepresentation i
  agrees : ∀ i (x : (s.subrepresentation i.succ).toSubmodule),
    ev i ⟨x, upper i x.property⟩ = (s.gradedProjection i).hom x
  partner : Equiv.Perm (Fin k)
  twice : Function.Involutive partner
  square : Function.Involutive T
  regular : ∀ i (x : domain i), T x ∈ domain (partner i)
  zero : ∀ i (x : domain i), ev i x = 0 → ev (partner i) ⟨T x, regular i x⟩ = 0

namespace QuotientDomains
variable (D : QuotientDomains s T)

theorem onto (i : Fin k) : Function.Surjective (D.ev i) := by
  intro w
  obtain ⟨x,rfl⟩ := s.gradedProjection_surjective i w
  exact ⟨_,D.agrees i x⟩

/-- Descend the twist on the enlarged domain to the actual quotient. -/
def descend (i : Fin k) : s.gradedRepresentation i →ₗ[ℂ] s.gradedRepresentation (D.partner i) :=
  let t := (T.comp (D.domain i).subtype).codRestrict (D.domain (D.partner i)) (D.regular i)
  (D.ev i).liftOfSurjective (D.onto i)
    ⟨(D.ev (D.partner i)).comp t, fun x hx => D.zero i x hx⟩

theorem descend_apply (i : Fin k) (x : D.domain i) :
    D.descend i (D.ev i x) = D.ev (D.partner i) ⟨T x, D.regular i x⟩ := by
  let t := (T.comp (D.domain i).subtype).codRestrict (D.domain (D.partner i)) (D.regular i)
  exact LinearMap.equivOfSurjective_apply (f := D.ev i) (m := x) (D.onto i)
    (g := (D.ev (D.partner i)).comp t) (fun y hy => D.zero i y hy)

private theorem descend_bijective (i : Fin k) : Function.Bijective (D.descend i) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    obtain ⟨x,rfl⟩ := D.onto i w
    rw [D.descend_apply] at hw
    have back := D.zero _ _ hw
    have vanish (j : Fin k) (hj : j = i) (hx : T (T x) ∈ D.domain j)
        (hz : D.ev j ⟨T (T x),hx⟩ = 0) : D.ev i x = 0 := by
      subst j
      rwa [show (⟨T (T x),hx⟩ : D.domain i) = x from Subtype.ext (D.square x)] at hz
    exact vanish _ (D.twice i) _ back
  · intro w
    obtain ⟨y,rfl⟩ := D.onto (D.partner i) w
    have hx : T y ∈ D.domain i := by simpa only [D.twice i] using D.regular _ y
    refine ⟨D.ev i ⟨T y,hx⟩,?_⟩
    rw [D.descend_apply]
    exact congrArg (D.ev _) (Subtype.ext (D.square y))

/-- The quotient identification needs no chosen section of evaluation. -/
def move (i : Fin k) : s.gradedRepresentation i ≃ₗ[ℂ] s.gradedRepresentation (D.partner i) :=
  LinearEquiv.ofBijective (D.descend i) (D.descend_bijective i)

/-- Outside the regular domain this extension plays no role. -/
def projection (i : Fin k) : R →ₗ[ℂ] s.gradedRepresentation i :=
  (D.ev i).exists_extend.choose

theorem projection_apply (i : Fin k) (x : R) (hx : x ∈ D.domain i) :
    D.projection i x = D.ev i ⟨x,hx⟩ :=
  LinearMap.congr_fun (D.ev i).exists_extend.choose_spec ⟨x,hx⟩

theorem projection_step (i : Fin k) (x : R) (hx : x ∈ s.subrepresentation i.succ) :
    D.projection i x = (s.gradedProjection i).hom ⟨x,hx⟩ :=
  (D.projection_apply i x (D.upper i hx)).trans (D.agrees i ⟨x,hx⟩)

private def step (s : ObjectRepFiltration R k) (a : ℕ) : Submodule ℂ R :=
  (s.subrepresentation ⟨min a k, by omega⟩).toSubmodule

private theorem step_eq (i : Fin (k+1)) : step s i.val = (s.subrepresentation i).toSubmodule := by
  unfold step
  rw [show (⟨min i.val k,by omega⟩ : Fin (k+1)) = i from Fin.ext (min_eq_left (by omega))]

def flag : PairedFlag T (fun i => ↥(s.gradedRepresentation i)) where
  F := step s
  mono _ _ h := s.monotone_subrepresentation (Fin.mk_le_mk.mpr (min_le_min_right _ h))
  first := by
    change step s (0 : Fin (k+1)).val = ⊥
    rw [step_eq,s.subrepresentation_zero]; rfl
  last := by
    change step s (Fin.last k).val = ⊤
    rw [step_eq,s.subrepresentation_last]; rfl
  p := D.projection
  onto i w := by
    obtain ⟨x,rfl⟩ := s.gradedProjection_surjective i w
    rw [show i.val+1 = i.succ.val from rfl, step_eq]
    exact ⟨x,x.property,D.projection_step i x x.property⟩
  exact i x := by
    change x ∈ step s i.succ.val → (D.projection i x = 0 ↔ x ∈ step s i.castSucc.val)
    rw [step_eq,step_eq]
    intro hx
    rw [D.projection_step i x hx]
    exact s.gradedProjection_eq_zero_iff i ⟨x,hx⟩
  partner := D.partner
  move := D.move
  compatible i x := by
    change x ∈ step s i.succ.val → T x ∈ step s (D.partner i).succ.val → _
    rw [step_eq,step_eq]
    intro hx _
    have hr := D.upper i hx
    rw [D.projection_apply i x hr,D.projection_apply _ _ (D.regular i ⟨x,hr⟩)]
    exact (D.descend_apply i ⟨x,hr⟩).symm

theorem actions (θ : G → G) (ht : ∀ g x, T (R.ρ g x) = R.ρ (θ g) (T x)) :
    D.flag.Actions R.ρ (fun i => (s.gradedRepresentation i).ρ) where
  stable a g x hx := (s.subrepresentation _).apply_mem_toSubmodule g hx
  twice a g x hx := by
    rw [ht, D.square x]
    exact (s.subrepresentation _).apply_mem_toSubmodule _ hx
  quotient i g x := by
    change x ∈ step s i.succ.val → D.projection i (R.ρ g x) =
      (s.gradedRepresentation i).ρ g (D.projection i x)
    rw [step_eq]
    intro hx
    rw [D.projection_step i x hx,D.projection_step i _
      ((s.subrepresentation i.succ).apply_mem_toSubmodule g hx)]
    exact (s.gradedProjection i).hom.isIntertwining _ _ g ⟨x,hx⟩

theorem moveTo_apply (i j : Fin k) (e : D.partner i = j) (x : D.domain i)
    (hy : T x ∈ D.domain j) :
    D.flag.moveTo i j e (D.ev i x) = D.ev j ⟨T x,hy⟩ := by
  subst j
  exact D.descend_apply i x

/-- To identify the operator at a fixed index it suffices to evaluate on the
original upper step. Its transform need only lie in the enlarged domain. -/
theorem fixed_eq (i : D.flag.Fixed) (U : Module.End ℂ (s.gradedRepresentation i.val))
    (hu : ∀ x : (s.subrepresentation i.val.succ).toSubmodule,
      D.projection i.val (T x) = U ((s.gradedProjection i.val).hom x)) :
    D.flag.fixedAction i = U := by
  ext w
  obtain ⟨x,rfl⟩ := s.gradedProjection_surjective i.val w
  let y : D.domain i.val := ⟨x,D.upper _ x.property⟩
  have hy : T y ∈ D.domain i.val := by
    have hi : D.partner i.val = i.val := i.property
    have h := D.regular i.val y
    rw [hi] at h
    exact h
  refine Eq.trans ?_ (hu x)
  rw [← D.agrees i.val x,D.projection_apply _ _ hy]
  exact D.moveTo_apply _ _ i.property y hy

end QuotientDomains
end Langlands.Endoscopy.TwistedAubert
