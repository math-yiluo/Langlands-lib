import Langlands.BaseChange.CyclicJacquetTableBlockPhase
import Langlands.BaseChange.CyclicJacquetBalancedTable
import Langlands.BaseChange.TwistedCharacter.UnramifiedTraceFamily
import Langlands.Representation.Classification.LeftCuspidalDerivative.Comparison
import Langlands.Representation.Classification.SegmentHeadProductFiniteness
import Langlands.Representation.Classification.SupercuspidalSupportUniquenessProof
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Twist.SubquotientProof

/-! # Irreducible twist-fixed grades of a cyclic Steinberg Jacquet module -/

open scoped BigOperators

noncomputable section

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric MinimalRepresentativeTables CyclicPrincipalSeriesRowFactorization
open PadicField.TopologicalData Unramified
open Classification.LeftCuspidalDerivative (exists_slot_map_ne_zero)

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {m r d : ℕ} (h : m + 1 = r * (d + 1)) (ζ : ℂˣ)
  {C : BlockShape (m + 1)} (w : MinimalRepresentatives (rowShape h) C)

attribute [local instance] heckeFieldTopology heckeGeneralLinearTopologicalGroup

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

set_option hygiene false in
local notation "A" => steinbergTableBlock.{u, v} F h ζ w

set_option hygiene false in
local notation "R" => steinbergTableRepresentation.{u, v} F h ζ w

set_option hygiene false in
local notation "χ" => unramifiedSmoothCharacter T ζ

set_option hygiene false in
local notation "δ" => ((χ).toMonoidHom.comp determinant).comp (C.leviEmbedding F.Carrier)

private theorem restrict_determinantCharacter_eq_piProduct :
    δ = piProductCharacter (fun i : Fin C.length =>
      (χ).toMonoidHom.comp (determinant : GeneralLinear (C.size i) F.Carrier →* F.Carrierˣ)) := by
  apply MonoidHom.ext
  intro g
  simp only [MonoidHom.comp_apply, piProductCharacter_apply,
    Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod]

set_option maxHeartbeats 1500000 in
private theorem tableBlockEqualRows_of_twistEquiv (i : Fin C.length) (hprim : IsPrimitiveRoot ζ r)
    (hz : ‖(ζ : ℂ)‖ = 1)
    (e : ((A) i).Equiv (twist ((χ).toMonoidHom.comp determinant) ((A) i))) :
    ∀ j k : Fin r, (tablesEquiv (rowShape h) C w).1 i j = (tablesEquiv (rowShape h) C w).1 i k := by
  let M := tableBlockSegmentDatum.{u, v} F h ζ w i
  let θ := (χ).toMonoidHom.comp
    (determinant : GeneralLinear (C.size i) F.Carrier →* F.Carrierˣ)
  let hθ : IsOpen (θ.ker : Set (GeneralLinear (C.size i) F.Carrier)) :=
    (χ).isOpen_ker.preimage ((T).generalLinearDeterminant (C.size i)).continuous
  obtain ⟨⟨b⟩, -, hb⟩ := cyclicJacquetTableBlockSupport.{u, v} F h ζ w i
  obtain ⟨hirr, hs⟩ := hb hprim hz
  let eb : M.induced ≅ M.induced.twist θ hθ :=
    SmoothRep.mkIso (b.trans (e.trans (twistEquiv θ b.symm)))
  have hmap := (hs.characterTwist χ).of_iso eb.symm
  have hfixed := glSupercuspidalSupportUniqueness.{max u v, u} p F T (C.size i)
    (C.positive i) M.induced hirr _ _ hmap hs
  exact cyclicJacquetTableBlockPhase.{u, v} F h ζ w i hprim hz hfixed

set_option maxHeartbeats 1500000 in
private theorem constantRows_eq_balanced
    (hc : ∀ i j k, (tablesEquiv (rowShape h) C w).1 i j = (tablesEquiv (rowShape h) C w).1 i k) :
    ∃ hdiv : ∀ i, r ∣ C.size i,
      tablesEquiv (rowShape h) C w = cyclicJacquetBalancedTable h C hdiv := by
  let a := tablesEquiv (rowShape h) C w
  have hr : 0 < r := by
    by_contra! hnr
    have : r = 0 := by omega
    simp [this] at h
  have hm (i : Fin C.length) (j : Fin r) : C.size i = r * a.1 i j := by
    calc
      C.size i = ∑ k : Fin r, a.1 i k := (a.2.1 i).symm
      _ = ∑ _ : Fin r, a.1 i j := Finset.sum_congr rfl fun k _ => hc i k j
      _ = r * a.1 i j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  refine ⟨fun i => ⟨a.1 i ⟨0, hr⟩, hm i ⟨0, hr⟩⟩, ?_⟩
  apply Subtype.ext
  funext i j
  change a.1 i j = C.size i / r
  rw [hm i j, Nat.mul_div_cancel_left _ hr]

/-- For a primitive `r`-th root `ζ` of complex norm one, each table grade is
irreducible and admissible. Equivalence with its `ζ`-determinant twist forces
every target block size to be divisible by `r` and gives the equal-row table. -/
def CyclicJacquetTableFixedStatement : Prop :=
  IsPrimitiveRoot ζ r → ‖(ζ : ℂ)‖ = 1 →
  IsAdmissible (R) ∧ (R).IsIrreducible ∧
    (Nonempty ((R).Equiv (twist δ (R))) →
      ∃ hdiv : ∀ i, r ∣ C.size i,
        tablesEquiv (rowShape h) C w = cyclicJacquetBalancedTable h C hdiv)

set_option maxHeartbeats 4000000 in
theorem cyclicJacquetTableFixed : CyclicJacquetTableFixedStatement.{u, v} F h ζ w := by
  intro hprim hz
  have hblock (i : Fin C.length) : IsAdmissible ((A) i) ∧ ((A) i).IsIrreducible := by
    obtain ⟨⟨b⟩, hh, hb⟩ := cyclicJacquetTableBlockSupport.{u, v} F h ζ w i
    exact ⟨isAdmissible_of_equiv b hh.isAdmissible,
      (Weil.IsomorphismInvariance.irreducible_iff b).mp (hb hprim hz).1⟩
  have : ∀ i, ((A) i).IsIrreducible := fun i => (hblock i).2
  have hR : (R).IsIrreducible := FiniteTensor.isIrreducible_external (A) fun i f =>
    (admissibleSchur_scalarEndomorphism ((A) i) (hblock i).1 (hblock i).2 f).exists
  refine ⟨FiniteTensor.isAdmissible_external (A) (fun i => (hblock i).1), hR, ?_⟩
  rintro ⟨e⟩
  let τ (i : Fin C.length) := twist ((χ).toMonoidHom.comp determinant) ((A) i)
  have htw : twist δ (R) = FiniteTensor.external τ := by
    rw [restrict_determinantCharacter_eq_piProduct F (C := C) ζ]
    exact twist_external_piProductCharacter _ _
  let e' := e.trans (equivOfRepresentationEq htw)
  have : (R).IsIrreducible := hR
  have hne : e'.toIntertwiningMap ≠ 0 := by
    intro he
    have hN : Nontrivial (R).asModule :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (C.Levi F.Carrier)) (R).asModule
    obtain ⟨x, hx⟩ := exists_ne (0 : (R).asModule)
    apply hx
    apply (R).asModuleEquiv.injective
    rw [(R).asModuleEquiv.map_zero]
    apply e'.toLinearEquiv.injective
    rw [e'.toLinearEquiv.map_zero]
    change e'.toIntertwiningMap ((R).asModuleEquiv x) = _
    rw [he]
    rfl
  apply constantRows_eq_balanced h w
  intro i
  obtain ⟨f, hf⟩ := exists_slot_map_ne_zero (A) τ e'.toIntertwiningMap hne i
  have : (τ i).IsIrreducible := (isIrreducible_twist_iff _ _).mpr (hblock i).2
  exact tableBlockEqualRows_of_twistEquiv F h ζ w i hprim hz
    (f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf))

end Langlands.BaseChange.CyclicJacquetTableRefinement
