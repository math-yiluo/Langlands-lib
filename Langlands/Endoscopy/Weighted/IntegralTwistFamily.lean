import Langlands.Endoscopy.Weighted.IntegralTwistRow
import Langlands.Endoscopy.Weighted.InducedRegularProof
import Langlands.Endoscopy.Weighted.DiagramMatchingClasses

/-! # Integral twists of one rational matching class family -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup

universe a b d e m v s u w t l

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular} {T : HyperspecialTwistData D.M B}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F
local notation "𝔤" => Additive (lieKernel D.G (SeparableClosure F))
local notation "i₀" => twistRationalMap F D.G

/-- A surviving twist has an integral torsion point even when its Lie fibre is empty.
The Lie representatives, both centralizers and the matching row use the same twist. -/
structure IntegralTwistFamily (R : CompactOrigin P.R H) (L : RationalLevi P T)
    (E : DiagramExponential D.G) (x₀ : 𝔤) {n : ℕ} {J : Fin n → Type s}
    (A : SurvivingClasses P j J) where
  y : Fin n → D.G.affinePoints 𝔸
  x : ∀ i, J i → 𝔤
  twist : ∀ i, y i ∈ twistLocus Γ ⊤ T.I
  unit : ∀ i, B.conj (y i)⁻¹ T.base ∈ T.unit
  reps : RepresentsTwistedLieClasses Γ i₀ T.N x₀ y (fun i => Set.range (x i))
  injective : ∀ i, Function.Injective (x i)
  full : ∀ i, A.I i = (rationalTwistSubgroup i₀ T.I (y i)).map L.f
  neutral : ∀ i, A.N i = (rationalTwistSubgroup i₀ T.N (y i)).map L.f
  point : ∀ i q, A.ϕ ⟨i, q⟩ = L.point (descentPoint B E.exp T.base (y i) (x i q))
  row : ∀ i q, IntegralTwistRow R L E (y i) (x i q)

namespace IntegralTwistFamily
variable {L : RationalLevi P T} {E : DiagramExponential D.G}
  {x₀ : Additive (lieKernel D.G (SeparableClosure F))}
  {n : ℕ} {J : Fin n → Type s} {A : SurvivingClasses P j J}

/-- The unipotent factor of the displayed Jordan decomposition belongs to
exactly the neutral subgroup used in computing the component divisor. -/
theorem ambient (W : IntegralTwistFamily R L E x₀ A) (i : Fin n) (q : J i) :
    L.f (W.row i q).u ∈ A.N i ∧
    IsTwistedJordan (residueChar F) P.R.space R.x (A.ϕ ⟨i,q⟩)
      (L.point (B.conj (W.y i)⁻¹ T.base)) (L.f (W.row i q).u) := by
  rw [W.neutral, W.point]
  exact ⟨⟨_, (W.row i q).neutral, rfl⟩, (W.row i q).jordan⟩

/-- Construct integral rows after any indexing of the rational Lie representatives. -/
def of_reps (W : DiagramRowRealization C M j L E x₀)
    (hd : x₀ ∈ E.domain) (hn : E.exp x₀ ∈ T.N)
    (y : Fin n → D.G.affinePoints 𝔸) (x : ∀ i, J i → 𝔤)
    (hy : ∀ i, y i ∈ twistLocus Γ ⊤ T.I) (hk : ∀ i, B.conj (y i)⁻¹ T.base ∈ T.unit)
    (hx : RepresentsTwistedLieClasses Γ i₀ T.N x₀ y (fun i => Set.range (x i)))
    (hinj : ∀ i, Function.Injective (x i))
    (hg : ∀ i, A.I i = (rationalTwistSubgroup i₀ T.I (y i)).map L.f ∧
      A.N i = (rationalTwistSubgroup i₀ T.N (y i)).map L.f)
    (hp : ∀ i q, A.ϕ ⟨i, q⟩ = L.point (descentPoint B E.exp T.base (y i) (x i q))) :
    IntegralTwistFamily R L E x₀ A where
  y := y
  x := x
  twist := hy
  unit := hk
  reps := hx
  injective := hinj
  full i := (hg i).1
  neutral i := (hg i).2
  point := hp
  row i q := Classical.choice (IntegralTwistRow.exists_of_row W hd hn (hy i) (hk i)
    (hx.1 i (Set.mem_range_self q)))

/-- Use the surviving part of a diagram enumeration, keeping its given labels. -/
theorem exists_of_enumeration (W : DiagramRowRealization C M j L E x₀)
    (hd : x₀ ∈ E.domain) (hn : E.exp x₀ ∈ T.N)
    (he : DiagramClassEnumeration j L E x₀) :
    ∃ (n : ℕ) (J : Fin n → Type), (∀ i, Finite (J i)) ∧
      ∃ A : SurvivingClasses P j J, Nonempty (IntegralTwistFamily R L E x₀ A) := by
  obtain ⟨⟨Y, t, ht, hk⟩, -, he'⟩ := he
  obtain ⟨-, -, ⟨z⟩, ⟨S, hS⟩, ha⟩ := he' t ht
  obtain ⟨-, -, -, -, hf⟩ := ha S hS
  obtain ⟨A, hg, hp, hfin, -⟩ := hf z
  refine ⟨_, _, hfin, A, ⟨of_reps (A := A) W hd hn (fun i => t (z i).val)
    (fun _ q => q.val.val.2) (fun i => ht.mem (z i).val) (fun i => hk _ (z i).property) ?_ ?_ hg ?_⟩⟩
  · have hr : ∀ i, Set.range (fun q : {q : {q : Y × 𝔤 // q.2 ∈ S q.1} //
        q.val.1 = (z i).val} => q.val.val.2) = S (z i).val := by
      intro i
      ext x
      constructor
      · rintro ⟨⟨⟨⟨k, x⟩, hx⟩, h⟩, rfl⟩
        change k = (z i).val at h
        subst k
        exact hx
      · exact fun hx => ⟨⟨⟨⟨_, x⟩, hx⟩, rfl⟩, rfl⟩
    simp_rw [hr]
    exact ⟨fun i => hS.1 _, fun i => hS.2.1 _, fun i => hS.2.2 _⟩
  · intro i q q' h
    exact Subtype.ext (Subtype.ext (Prod.ext (q.property.trans q'.property.symm) h))
  · intro i q
    refine (hp ⟨i,q⟩).trans ?_
    change L.point (descentPoint B E.exp T.base (t q.val.val.1) q.val.val.2) = _
    rw [q.property]

end IntegralTwistFamily

open scoped Classical in
/-- Sum the isolated fibres before cancelling the component divisor at each label. -/
theorem SurvivingClasses.transferred_eq_average
    {K : Type t} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    {P : InducedRegular.{u,v,w,t,e,l} K} {j : P.L.rows.regular}
    {n : ℕ} {J : Fin n → Type s} [∀ i, Fintype (J i)] (A : SurvivingClasses P j J) :
    (P.sums j).transferred = (n : ℂ)⁻¹ * ∑ i, ∑ q : J i,
      (P.sums j).factor (A.label ⟨i,q⟩) * (P.sums j).integral (A.label ⟨i,q⟩) := by
  change (∑ r, P.transferTerm j r) = _
  refine (Finset.sum_congr rfl fun r _ => A.fibre (P.comparison unitSpan movingOrder) r).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [InducedRegular.transferTerm, A.index_eq, mul_comm, div_mul_cancel₀]
  exact_mod_cast (P.sums j).finiteIndex _

end Langlands.Endoscopy.Weighted.Unramified
