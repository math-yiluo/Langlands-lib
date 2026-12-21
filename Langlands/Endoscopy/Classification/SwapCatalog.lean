import Langlands.Endoscopy.Classification.SwapAlignment
import Langlands.Endoscopy.Classification.LocalAubertDiagonal
import Langlands.Endoscopy.CoTempered.StarCatalog
import Langlands.Endoscopy.CoTempered.SwapPresentation
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof
import Langlands.Representation.Category.SubrepresentationRange

/-! # Interchanging blocks in common Weil coordinates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter Parameter.LocalKind CoTempered Matrix
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Weil.FiniteIndexRestrictionSemisimplicity
open scoped Classical
universe u v w i g r o l a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {V : Type l} [Group V] [TopologicalSpace V]

/-- The pullback of a twisting character is common to all block classes.
The twist comparison is made on the entire Arthur source. -/
def CommonTwist (B : PacketTable.{u,v,w,i,g,r,o} K)
    (ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)) : Prop :=
  ∀ η, B.C.character η → (∀ z, η (B.C.conjugate z) = (η z)⁻¹) →
    ∃ ξ : V →* ℂˣ, ∀ b, ∃ (χ : V →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ))),
      χ.toMonoidHom = ξ ∧
      (⟨_,aClassOf (ρ (B.C.twist η b))⟩ : Σ k, AClass nonarchimedean V k) =
        ⟨_,twistAClass χ hc (aClassOf (ρ b))⟩

theorem OrdinaryCatalog.commonTwist {B : PacketTable.{u,v,w,i,g,r,o} (W := W) none}
    (M : B.OrdinaryCatalog) : B.CommonTwist M.rep :=
  fun η hη h => ⟨η.comp M.toUnits, M.twist η hη h⟩

section Quadratic
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{l} p} {E : Extension F}
    {s : QuadraticWeilLift F E} {q : Quadratic W} {B : PacketTable.{u,v,w,i,g,r,o} (some q)}

theorem commonTwist_quadratic (R : ECR.WeilCatalog B.C s) :
    B.CommonTwist (fun b => (R.realize b).out) := by
  intro η hη h
  let χ := R.pull.character η hη
  have hc := (finite_selfDual_character χ s.action s.norm_action
    (R.pull.selfDual η hη h)).isCompact.closure
  refine ⟨χ.toMonoidHom, fun b => ⟨χ, hc, rfl, ?_⟩⟩
  change (⟨_, Quotient.mk _ (R.realize (B.C.twist η b)).out⟩ : ECR.SizedArthur F E) =
      ⟨_, twistAClass χ hc (Quotient.mk _ (R.realize b).out)⟩
  rw [Quotient.out_eq, Quotient.out_eq]
  exact R.twist η hη h b

end Quadratic

private theorem twisted_trace {m n : ℕ} (P : ARep nonarchimedean V m)
    (Q : ARep nonarchimedean V n) (χ : V →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ)))
    (h : (⟨_,aClassOf Q⟩ : Σ k, AClass nonarchimedean V k) =
      ⟨_, twistAClass χ hc (aClassOf P)⟩) (w : V) (d a : SL₂) :
    Matrix.trace (Q.val ((w,d),a)).val = (χ w : ℂ) * Matrix.trace (P.val ((w,d),a)).val := by
  have e : n = m := congrArg Sigma.fst h
  subst n
  have he : aClassOf (twistA χ hc P) = aClassOf Q := eq_of_heq (Sigma.mk.inj h).2.symm
  obtain ⟨u, hu⟩ := Quotient.exact he
  have hq : Q.val ((w,d),a) = u * (twistA χ hc P).val ((w,d),a) * u⁻¹ := by
    rw [hu, mul_inv_cancel_right]
  rw [hq, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]
  change Matrix.trace (GeneralLinearGroup.scalar _ (χ w) * P.val ((w,d),a)).val = _
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul, Matrix.trace_smul, smul_eq_mul]

namespace BlockModels
variable {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.BlockModels ρ)

include M in
theorem twist_trace (tw : B.CommonTwist ρ) (x : Key K) (η) (hη : B.C.character η)
    (hs : ∀ z, η (B.C.conjugate z) = (η z)⁻¹) :
    ∃ ξ : x.G.Weil →* ℂˣ, ∀ b w d a,
      Matrix.trace ((B.block x.G x.field_eq (B.C.twist η b)).val ((w,d),a)).val =
        (ξ w : ℂ) * Matrix.trace ((B.block x.G x.field_eq b).val ((w,d),a)).val := by
  obtain ⟨ξ,hξ⟩ := tw η hη hs
  refine ⟨ξ.comp (M.weil x.G x.field_eq).toMonoidHom, ?_⟩
  intro b w d a
  obtain ⟨χ,hc,rfl,ht⟩ := hξ b
  obtain ⟨v,rfl⟩ := (M.weil x.G x.field_eq).symm.surjective w
  rw [M.trace, M.trace, twisted_trace _ _ _ _ ht]
  change _ = (χ (M.weil x.G x.field_eq ((M.weil x.G x.field_eq).symm v)) : ℂ) * _
  rw [MulEquiv.apply_symm_apply]

/-- Linear independence at just one key detects the commutation relation. -/
def interchange (tw : B.CommonTwist ρ) (s : Equiv.Perm B.C.Block)
    (ex : ∀ y, ExchangesAt B y s)
    (li : LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val)) : B.BlockInterchange where
  op := s
  trace y b z := (ex y).trace b z.1.1 z.1.2 z.2
  twist η hη hs b := by
    obtain ⟨ξ,hξ⟩ := M.twist_trace tw x η hη hs
    apply li.injective
    funext ⟨⟨w,d⟩,a⟩
    exact (hξ _ _ _ _).trans ((congrArg ((ξ w : ℂ) * ·) ((ex x).trace b w d a)).trans
      (((ex x).trace (B.C.twist η b) w d a).trans (hξ b w a d)).symm)

end BlockModels

/-- Complete reducibility on local Weil subgroups supplies the required
semisimplicity on all group indices with these field coordinates. -/
theorem semisimpleParameters_of_weil {p : ℕ} [Fact p.Prime]
    (F : PadicField.{l} p) (E : Extension F)
    (hc : ∀ G : Index (Quadratic W), G.extension = K →
      ∃ e : G.Weil ≃* ↥(weilSubgroup F E), Continuous e.symm) : SemisimpleParameters K := by
  intro G h ρ
  obtain ⟨e, he⟩ := hc G h
  let σ := transportARep e he ρ
  have hr : Set.range (matrixObject ρ.val).representation =
      Set.range (matrixObject σ.val).representation := by
    ext z
    constructor
    · rintro ⟨⟨⟨w,d⟩,a⟩,rfl⟩
      obtain ⟨v,rfl⟩ := e.symm.surjective w
      exact ⟨((v,d),a),rfl⟩
    · rintro ⟨⟨⟨w,d⟩,a⟩,rfl⟩
      exact ⟨((e.symm w,d),a),rfl⟩
  exact (isSemisimpleRepresentation_iff_of_range_eq _ _ hr).mpr
    ((completeReducibility F E G.degree).2 σ)

/-- Apply the occurrence comparison to the same permutation that acts on
block classes and to the given quotient on the component group. -/
theorem Swap.exists_blocks (d : B.Swap x) (F : B.BlockInterchange)
    (labels : SwapLabelsStatement.{u,v,w,i,g,r,o}) (hp : ∀ z, B.Presents z)
    (ex : ExchangesAt B x F.op) (h : SwapComponent F.op d)
    (li : LinearIndependent ℂ (fun b : B.C.Block => fun z =>
      Matrix.trace ((B.block x.G x.field_eq b).val z).val)) :
    ∃ J : d.Blocks, J.Carries F := by
  obtain ⟨_,_,total,e,he,iso,dim⟩ := labels x d.φ F.op d.swapped (hp x) (hp _) ex li
  exact ⟨⟨e,iso,dim,fun j => h _ _ (he j)⟩,total.symm,he⟩

/-- One local field identification suffices for every index of the table. -/
theorem semisimpleParameters_of_key {p : ℕ} [Fact p.Prime]
    (F : PadicField.{l} p) (E : Extension F) (x : Key K)
    (e : x.G.Weil ≃ₜ* ↥(weilSubgroup F E)) : SemisimpleParameters K := by
  apply semisimpleParameters_of_weil F E
  intro G h
  have aux : ∀ G H : Index (Quadratic W), G.extension = H.extension →
      Nonempty (G.Weil ≃ₜ* H.Weil) := by
    intro G H hg
    cases G <;> cases H <;> simp only [Index.extension, Option.some.injEq, reduceCtorEq] at hg
    all_goals first | exact ⟨ContinuousMulEquiv.refl _⟩ |
      subst_vars; exact ⟨ContinuousMulEquiv.refl _⟩
  obtain ⟨d⟩ := aux G x.G (h.trans x.field_eq.symm)
  exact ⟨(d.trans e).toMulEquiv, (d.trans e).symm.continuous⟩

/-- Assemble the same occurrence comparison at every key with a given
component identification. The permutation is fixed before choosing a key. -/
theorem BlockModels.exists_interchange
    {ρ : ∀ b, ARep nonarchimedean V (B.C.dim b)} (M : B.BlockModels ρ)
    (catalog : StarCatalogStatement.{u,v,w,i,g,r,o,l})
    (labels : SwapLabelsStatement.{u,v,w,i,g,r,o}) (A : PacketCoordinates B)
    (ground : GroundCompatible M) (tw : B.CommonTwist ρ) (hp : ∀ z, B.Presents z)
    (s : Equiv.Perm B.C.Block) (ex : ∀ y, ExchangesAt B y s) :
    ∃ F : B.BlockInterchange, F.op = s ∧ ∀ (y : Key K) (d : B.Swap y),
      SwapComponent s d → ∃ J : d.Blocks, J.Carries F := by
  have li := (catalog A M ground).2
  let F := M.interchange tw s ex (li A.base)
  exact ⟨F, rfl, fun y d h => d.exists_blocks F labels hp (ex y) h (li y)⟩

end Langlands.Endoscopy.Classification.PacketTable
