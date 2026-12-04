import Langlands.GroupScheme.Rational.MaximalSplitGeneratedCell

/-! # Products of rational points through a neighbourhood of the identity

Over an algebraically closed field, let `φ : P → M` and `ψ : Q → M` be homomorphisms of group
schemes, where `P` and `Q` are irreducible and locally of finite type, and let `Ω` be an open
subset of `M` containing the identity. If every product `φ(p) ψ(q)` of rational points located
in `Ω` belongs to a set `S`, then every product `φ(p) ψ(q)` belongs to the rational-point
closure of `S`. The proof slices in two steps. For `q` with `ψ(q)` located in `Ω`, the points
`p` with `φ(p) ψ(q)` in `Ω` form an open subset of `P` containing the identity, whose rational
points are dense; this extends the inclusion to all `p` for those `q`. Density of the rational
points located in the open subset `ψ⁻¹(Ω)` of `Q` then extends it to all `q`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]

/-- A morphism `Φ : P → M` of underlying schemes sends the rational-point closure of `S` into
the rational-point closure of `S'` once it sends the points of `S` there. -/
theorem comp_mem_rationalPointClosure_of_hom {P M : GroupScheme (Spec (CommRingCat.of k))}
    {S : Set (rationalPoints P)} {S' : Set (rationalPoints M)} (Φ : P.X ⟶ M.X)
    (hΦ : ∀ s ∈ S, s ≫ Φ ∈ rationalPointClosure M S')
    {x : rationalPoints P} (hx : x ∈ rationalPointClosure P S) :
    x ≫ Φ ∈ rationalPointClosure M S' := by
  have himage : Φ.left '' rationalPointImage P S ⊆ closure (rationalPointImage M S') := by
    rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    exact hΦ s hs
  have h := image_closure_subset_closure_image Φ.left.continuous ⟨_, hx, rfl⟩
  change Φ.left (x.left (IsLocalRing.closedPoint k)) ∈ closure (rationalPointImage M S')
  exact closure_minimal himage isClosed_closure h

variable [IsAlgClosed k] {P Q M : GroupScheme (Spec (CommRingCat.of k))}

/-- **Slicing.** Let `P` and `Q` be irreducible group schemes locally of finite type over an
algebraically closed field, `φ : P → M` and `ψ : Q → M` homomorphisms and `Ω` an open subset
of `M` containing the identity. If every product `φ(p) ψ(q)` of rational points located in `Ω`
lies in `S`, then every product `φ(p) ψ(q)` lies in the rational-point closure of `S`. -/
theorem map_mul_map_mem_rationalPointClosure
    [LocallyOfFiniteType P.X.hom] [IrreducibleSpace P.X.left]
    [LocallyOfFiniteType Q.X.hom] [IrreducibleSpace Q.X.left]
    (φ : P ⟶ M) (ψ : Q ⟶ M) (Ω : M.X.left.Opens)
    (hΩ : (1 : rationalPoints M).left (IsLocalRing.closedPoint k) ∈ Ω)
    {S : Set (rationalPoints M)}
    (hS : ∀ (p : rationalPoints P) (q : rationalPoints Q),
      (rationalPoints.map φ p * rationalPoints.map ψ q).left (IsLocalRing.closedPoint k) ∈ Ω →
        rationalPoints.map φ p * rationalPoints.map ψ q ∈ S)
    (p : rationalPoints P) (q : rationalPoints Q) :
    rationalPoints.map φ p * rationalPoints.map ψ q ∈ rationalPointClosure M S := by
  have step (q : rationalPoints Q)
      (hq : (rationalPoints.map ψ q).left (IsLocalRing.closedPoint k) ∈ Ω)
      (p : rationalPoints P) :
      rationalPoints.map φ p * rationalPoints.map ψ q ∈ rationalPointClosure M S := by
    obtain ⟨ρ, hρ⟩ := exists_comp_eq_mul_right (H := M) (rationalPoints.map ψ q)
    let Φ : P.X ⟶ M.X := φ.hom.hom ≫ ρ
    have hΦ (p' : rationalPoints P) :
        p' ≫ Φ = rationalPoints.map φ p' * rationalPoints.map ψ q := by
      rw [← Category.assoc]
      exact hρ _
    let V : P.X.left.Opens := Φ.left ⁻¹ᵁ Ω
    have hV : (V : Set P.X.left).Nonempty := by
      refine ⟨(1 : rationalPoints P).left (IsLocalRing.closedPoint k), ?_⟩
      change ((1 : rationalPoints P) ≫ Φ).left (IsLocalRing.closedPoint k) ∈ Ω
      rw [hΦ, map_one, one_mul]
      exact hq
    have hp : p ∈ rationalPointClosure P {p' | p'.left (IsLocalRing.closedPoint k) ∈ V} := by
      rw [MaximalSplitSubgroup.rationalPointClosure_located_eq_univ V hV]
      exact Set.mem_univ p
    rw [← hΦ]
    refine comp_mem_rationalPointClosure_of_hom Φ (fun p' hp' => ?_) hp
    rw [hΦ]
    apply subset_rationalPointClosure
    apply hS
    rw [← hΦ]
    exact hp'
  obtain ⟨l, hl⟩ := exists_comp_eq_mul_left (H := M) (rationalPoints.map φ p)
  let Ψ : Q.X ⟶ M.X := ψ.hom.hom ≫ l
  have hΨ (q' : rationalPoints Q) :
      q' ≫ Ψ = rationalPoints.map φ p * rationalPoints.map ψ q' := by
    rw [← Category.assoc]
    exact hl _
  let V : Q.X.left.Opens := ψ.hom.hom.left ⁻¹ᵁ Ω
  have hV : (V : Set Q.X.left).Nonempty := by
    refine ⟨(1 : rationalPoints Q).left (IsLocalRing.closedPoint k), ?_⟩
    change (rationalPoints.map ψ 1).left (IsLocalRing.closedPoint k) ∈ Ω
    rw [map_one]
    exact hΩ
  have hq : q ∈ rationalPointClosure Q {q' | q'.left (IsLocalRing.closedPoint k) ∈ V} := by
    rw [MaximalSplitSubgroup.rationalPointClosure_located_eq_univ V hV]
    exact Set.mem_univ q
  rw [← hΨ]
  refine comp_mem_rationalPointClosure_of_hom Ψ (fun q' hq' => ?_) hq
  rw [hΨ]
  exact step q' hq' p

end Langlands.GroupScheme
