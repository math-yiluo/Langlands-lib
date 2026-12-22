import Langlands.Endoscopy.Weighted.DiagramMatchingRow
import Mathlib.GroupTheory.DoubleCoset

/-! # Rational matching classes of a compact regular argument -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open Langlands.Endoscopy.Weighted.Unramified
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

universe a b d e m v

/-- Choose each surviving double class with its base point in the unit. -/
theorem exists_integral_twist_representatives {G : Type a} [Group G] {X : Type v}
    (Γ : Type b) [Group Γ] [MulDistribMulAction Γ G]
    (B : TwistedSpace G X) (M I : Subgroup G) (η : X) (U : Set X) :
    ∃ (Y : Type a) (t : Y → G), TwistRepresentatives Γ M I t ∧
      ∀ i, twistSurvives Γ B M η U (t i) → B.conj (t i)⁻¹ η ∈ U := by
  let H := M ⊓ fixedGroup Γ G
  let q := DoubleCoset.mk H I
  let Y := q '' twistLocus Γ M I
  have h : ∀ i : Y, ∃ t ∈ twistLocus Γ M I, q t = i.val ∧
      (twistSurvives Γ B M η U t → B.conj t⁻¹ η ∈ U) := by
    intro i
    obtain ⟨y, hy, he⟩ := i.property
    by_cases hs : twistSurvives Γ B M η U y
    · obtain ⟨g, hg, hu⟩ := hs
      refine ⟨g * y, ⟨M.mul_mem hg.1 hy.1, ?_⟩, ?_, fun _ => hu⟩
      · intro σ
        have hσ : σ • g = g := hg.2 σ
        rw [smul_mul', hσ, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        exact hy.2 σ
      · exact (DoubleCoset.eq.mpr ⟨g, hg, 1, I.one_mem, (mul_one _).symm⟩).symm.trans he
    · exact ⟨y, hy, he, fun h' => (hs h').elim⟩
  choose t ht hq hu using h
  refine ⟨Y, t, ⟨ht, ?_, ?_⟩, hu⟩
  · intro y hy
    let i : Y := ⟨q y, y, hy, rfl⟩
    exact ⟨i, DoubleCoset.eq.mp (hq i)⟩
  · intro i j g hg k hk he
    exact Subtype.ext ((hq i).symm.trans
      ((DoubleCoset.eq.mpr ⟨g, hg, k, hk, he⟩).trans (hq j)))

open scoped CategoryTheory.MonObj
attribute [local instance] diagramTopology affineGroup

/-- A different rational representative of the target with the same diagram
locus leaves the source chart and the original row realization unchanged. -/
theorem diagram_row_change_target {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
    {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
    {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
    (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O)
    (M : DiagramLeviModel C) (j : P.L.rows.regular) (h : DiagramRowModel C M j)
    (gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F)))
    (hr : Z.RationalH gamma) (he : O.diagramLocus gamma = O.diagramLocus (C.target (P.L.q j.val))) :
    ∃ (C' : DiagramLevi (D := D) (Z := Z) (B := B) P R O) (M' : DiagramLeviModel C'),
      C'.target (P.L.q j.val) = gamma ∧ DiagramRowModel C' M' j ∧
      ∀ {T : HyperspecialTwistData D.M B} (L : RationalLevi P T) E Z₀,
        DiagramRowRealization C' M' j L E Z₀ → DiagramRowRealization C M j L E Z₀ := by
  classical
  let C' : DiagramLevi (D := D) (Z := Z) (B := B) P R O := {
    C with
    target := fun y => if y = P.L.q j.val then gamma else C.target y
    target_rational := by
      intro y
      split
      · exact hr
      · exact C.target_rational y
    frame := by
      intro k x y hk
      change C.coordinates.geometric x ∈
        O.diagramLocus (if y = P.L.q j.val then gamma else C.target y)
      split
      · rename_i hy
        subst y
        rw [he]
        exact C.frame k x _ hk
      · exact C.frame k x _ hk }
  let M' : DiagramLeviModel C' :=
    ⟨M.f, M.continuous, M.intersection, M.geometric, M.origin, M.ambient, M.integral, M.split⟩
  have ht : C'.target (P.L.q j.val) = gamma := ite_eq_left rfl
  refine ⟨C', M', ht, ⟨?_, h.indexed, h.closed, h.neutral⟩, ?_⟩
  · intro x T hx
    have hy : C.coordinates.geometric x ∈ O.diagramLocus (C'.target (P.L.q j.val)) := ⟨T, hx⟩
    rw [ht, he] at hy
    obtain ⟨T', hT⟩ := hy
    exact h.converse x T' hT
  · intro T L E Z₀ h'
    exact ⟨h'.group, h'.point, h'.locus, h'.connected, h'.torsion, h'.unipotent⟩

/-- The full family and the finite family over surviving twists. The label
map and its fibres use the original rational class representatives. -/
def DiagramClassEnumeration {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {X : Type v} {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
    {P : InducedRegular.{a,b,d,0,e,0} F} (r : P.L.rows.regular)
    {T : HyperspecialTwistData D.M B} (L : RationalLevi P T) (E : DiagramExponential D.G)
    (Z₀ : Additive (lieKernel D.G (SeparableClosure F))) : Prop :=
  let K := SeparableClosure F
  let Γ := K ≃ₐ[F] K
  let j := twistRationalMap F D.G
  let 𝔤 := Additive (lieKernel D.G K)
  let G := D.G.affinePoints (CommAlgCat.of F K)
  let survives := twistSurvives Γ B ⊤ T.base T.unit
  (∃ (Y : Type) (t : Y → G), TwistRepresentatives Γ ⊤ T.I t ∧
    ∀ i, survives (t i) → B.conj (t i)⁻¹ T.base ∈ T.unit) ∧
  (∀ k, P.R.space.centralizer ((P.sums r).δ k) ≤ P.M) ∧
  ∀ {Y : Type} (t : Y → G), TwistRepresentatives Γ ⊤ T.I t →
    let good := {i // survives (t i)}
    let h := Nat.card good
    let I := fun i => rationalTwistSubgroup j T.I (t i)
    let N := fun i => rationalTwistSubgroup j T.N (t i)
    Finite good ∧ Nonempty good ∧ Nonempty (Fin h ≃ good) ∧
    (∃ S, RepresentsTwistedLieClasses Γ j T.N Z₀ t S) ∧
    ∀ S, RepresentsTwistedLieClasses Γ j T.N Z₀ t S →
      let Ξ := {q : Y × 𝔤 // q.2 ∈ S q.1}
      let ϕ : Ξ → X := fun q => descentPoint B E.exp T.base (t q.1.1) q.1.2
      let ψ : Ξ → P.R.X := L.point ∘ ϕ
      DescentFamily B j.range (fun q => q.1.1) ϕ (fun i => (I i).map j) (fun i => (N i).map j) ∧
      (∀ q, ψ q ∈ P.locus r) ∧
      (∀ δ ∈ P.locus r, ∃ q, P.R.space.IsConjugate P.M δ (ψ q)) ∧
      (∀ q g, P.R.space.conj g (ψ q) ∈ P.R.coset → survives (t q.1.1)) ∧
      ∀ z : Fin h ≃ good,
        let fibres := fun i => {q : Ξ // q.1.1 = (z i).val}
        ∃ A : SurvivingClasses P r fibres,
          (∀ i, A.I i = (I (z i).val).map L.f ∧ A.N i = (N (z i).val).map L.f) ∧
          (∀ q, A.ϕ q = ψ q.2.val) ∧ (∀ i, Finite (fibres i)) ∧
          ∀ k, k ∈ Set.range A.label →
            let m := ((P.sums r).connected k).relIndex
              (P.R.space.centralizer ((P.sums r).δ k))
            Nat.card {q // A.label q = k} * m = h ∧ Nat.card {q // A.label q = k} = h / m

/-- The compact argument with an integral unramified diagram. Neither the
geometric orbit representative nor the rational matching classes are inputs. -/
def DiagramMatchingClassesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v},
    let K := SeparableClosure F
    let 𝕂 := CommAlgCat.of F K
    ∀ {B : TwistedSpace (D.G.affinePoints 𝕂) X}
      {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
      {H : Type m} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
      {R : CompactOrigin P.R H} (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O)
      (M : DiagramLeviModel C) (j : P.L.rows.regular),
    WaldspurgerGroupBound F D.G → Nonempty (AmbientUnitPosition P R.i R.x) →
    DiagramRowModel C M j →
    ∀ gamma, Z.RationalH gamma → O.diagramLocus gamma = O.diagramLocus (C.target (P.L.q j.val)) →
    ∀ (J : DiagramJordan D gamma) {Q : DiagramUnramified O J.ε}
      {s c h b g p n : DiagramPinned F K} {L : DiagramLieData s c h b g}
      {V : DiagramReferenceCoordinates D L.D s.datum}
      {W : V.Comparison Q} {U : DiagramUnramifiedCharts Q L V}
      {I : DiagramInnerData L p} {S : DiagramShiftData I n}
      (A : DiagramUnramifiedAlignment U S) (r : Differential W),
    D.HasPinning → HasFixedRegularDirection D.t D.α → D.Toral gamma →
    IsQuasiSplit b.group → DiagramUnramifiedAlignment.Regular L r gamma →
    (∀ δ, O.GeometricPair gamma δ → IsMulCommutative (B.centralizer δ)) →
    ∃ (J' : DiagramMatchingParameter A r gamma J.unipotent) (ℓ : RationalLevi P Q.point.twist),
      DiagramRowRealization C M j ℓ J'.E J'.Z₀ ∧ DiagramClassEnumeration j ℓ J'.E J'.Z₀


end Langlands.Endoscopy.Weighted
