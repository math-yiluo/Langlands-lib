import Langlands.AbelianScheme.Tate.PrimePowerTorsionDensity

/-! # Density of prime-power torsion for primes invertible in the field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme.Tate.PrimePowerTorsion

universe u

section Locus

variable {K : Type u} [Field K] [IsAlgClosed K]
  (A : AbelianScheme (Spec (CommRingCat.of K))) (p : ℕ) (hp : (p : K) ≠ 0)

include hp

/-- Multiplication by `p` maps the actual `p`-power torsion locus onto itself when `p` is
nonzero in the algebraically closed field. -/
theorem image_locus_multiplication_of_ne_zero :
    (GroupScheme.multiplication A.toGrp (p : ℤ)).hom.hom.left ''
      locus A p = locus A p := by
  apply Set.Subset.antisymm
  · exact Set.image_subset_iff.mpr (multiplication_prime_mapsTo_locus A p)
  · rintro x ⟨n, s, hs, hsx⟩
    obtain ⟨t, ht⟩ := algClosedPointDivisibility _ A K (𝟙 _) p hp s
    refine ⟨t.left (default : Spec (CommRingCat.of K)), ⟨n + 1, t, ?_, rfl⟩, ?_⟩
    · rw [pow_succ, Nat.mul_comm (p ^ n) p, pow_mul, ht, hs]
    · rw [← pow_prime_section_apply A p t, ht, hsx]

/-- The Zariski closure of the `p`-power torsion locus is its own full inverse image under
multiplication by `p`, when `p` is nonzero in the field. -/
theorem preimage_closure_locus_multiplication_of_ne_zero :
    (GroupScheme.multiplication A.toGrp (p : ℤ)).hom.hom.left ⁻¹'
      closure (locus A p) = closure (locus A p) := by
  let f := (GroupScheme.multiplication A.toGrp (p : ℤ)).hom.hom.left
  have : Etale f := multiplication_etale_of_field A p hp
  rw [f.isOpenMap.preimage_closure_eq_closure_preimage f.continuous]
  apply Set.Subset.antisymm
  · exact (closure_mono (preimage_locus_subset_closure A p)).trans_eq
      closure_closure
  · exact closure_mono (multiplication_prime_mapsTo_locus A p)

/-- The Zariski closure of the `p`-power torsion locus maps onto itself under multiplication
by `p`, when `p` is nonzero in the field. -/
theorem image_closure_locus_multiplication_of_ne_zero :
    (GroupScheme.multiplication A.toGrp (p : ℤ)).hom.hom.left ''
      closure (locus A p) = closure (locus A p) := by
  let f := (GroupScheme.multiplication A.toGrp (p : ℤ)).hom.hom.left
  have : IsFinite f := multiplication_isFinite_of_ne_zero A p hp
  rw [← f.isClosedMap.closure_image_eq_of_continuous f.continuous,
    image_locus_multiplication_of_ne_zero A p hp]

end Locus

section Connectedness

variable {K : Type u} [Field K] [IsAlgClosed K]
  (A : AbelianScheme (Spec (CommRingCat.of K))) (p : ℕ) (hp : (p : K) ≠ 0)

include hp

/-- The Zariski closure of the `p`-power torsion locus is connected when `p` is nonzero in
the algebraically closed field. -/
theorem isConnected_closure_locus_of_ne_zero :
    _root_.IsConnected (closure (locus A p)) := by
  have : CompactSpace A.X.left := QuasiCompact.compactSpace_of_compactSpace A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsNoetherian A.X.left := {}
  let T := locus A p
  let C := closure T
  let f : A.X.left → A.X.left :=
    (GroupScheme.multiplication A.toGrp (p : ℤ)).hom.hom.left
  have hf : Continuous f :=
    (GroupScheme.multiplication A.toGrp (p : ℤ)).hom.hom.left.continuous
  have himage : f '' C = C := image_closure_locus_multiplication_of_ne_zero A p hp
  have hmap : Set.MapsTo f C C := by
    intro x hx
    rw [← himage]
    exact Set.mem_image_of_mem f hx
  let F : C → C := fun x => ⟨f x.1, hmap x.2⟩
  have hF : Continuous F := (hf.comp continuous_subtype_val).subtype_mk _
  have hFsurj : Function.Surjective F := by
    intro x
    have hx : x.1 ∈ f '' C := by rw [himage]; exact x.2
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨⟨y, hy⟩, Subtype.ext hxy⟩
  let s : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ A.X := 1
  let e := s.left (default : Spec (CommRingCat.of K))
  have heT : e ∈ T := ⟨0, s, by simp [s], rfl⟩
  let E : C := ⟨e, subset_closure heT⟩
  have hFE : F E = E := by
    apply Subtype.ext
    change f e = e
    dsimp only [f, e]
    rw [← pow_prime_section_apply A p s]
    simp [s]
  have hiter (n : ℕ) (x : C) : (F^[n] x).1 = f^[n] x.1 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
  have hTdense : Dense (Subtype.val ⁻¹' T : Set C) := by
    apply Subtype.dense_iff.mpr
    have himg : Subtype.val '' (Subtype.val ⁻¹' T : Set C) = T := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, subset_closure hx⟩, hx, rfl⟩
    rw [himg]
  have : ConnectedSpace C :=
    connectedSpace_of_dense_iterate_fixed F hF hFsurj E hFE _ hTdense (by
      rintro x ⟨n, t, ht, htx⟩
      refine ⟨n, Subtype.ext ?_⟩
      rw [hiter, ← htx, multiplication_prime_iterate_section, ht])
  exact isConnected_iff_connectedSpace.mpr this

/-- The Zariski closure of the `p`-power torsion locus is the image of a closed immersion
from an actual abelian scheme, when `p` is nonzero in the algebraically closed field. -/
theorem closureAbelianScheme_exists_of_ne_zero :
    ∃ (B : AbelianScheme (Spec (CommRingCat.of K))) (f : B ⟶ A),
      IsClosedImmersion (AbelianScheme.hom f) ∧
      Set.range (AbelianScheme.hom f) = closure (locus A p) := by
  obtain ⟨G, f, hi, hs, hpr, hrange⟩ :=
    closureGroupScheme_exists A p
  have : IsClosedImmersion (CommGroupScheme.hom f) := hi
  have : Smooth G.X.hom := hs
  have : IsProper G.X.hom := hpr
  have hconn : _root_.IsConnected (Set.range (CommGroupScheme.hom f)) := by
    rw [hrange]
    exact isConnected_closure_locus_of_ne_zero A p hp
  have : ConnectedSpace G.X.left := by
    obtain ⟨_, ⟨x, rfl⟩⟩ := hconn.nonempty
    refine connectedSpace_iff_univ.mpr ⟨⟨x, Set.mem_univ _⟩, ?_⟩
    apply (CommGroupScheme.hom f).isClosedEmbedding.isInducing.isPreconnected_image.mp
    simpa only [Set.image_univ] using hconn.isPreconnected
  have : GeometricallyConnected G.X.hom :=
    Langlands.AlgebraicGeometry.algClosedConnected K G.X.left G.X.hom
  let B : AbelianScheme (Spec (CommRingCat.of K)) := { G with }
  let j : B ⟶ A := f
  exact ⟨B, j, hi, hrange⟩

end Connectedness

section Density

variable {K : Type u} [Field K] [IsAlgClosed K]
  (A : AbelianScheme (Spec (CommRingCat.of K))) (p : ℕ) [Fact p.Prime] (hp : (p : K) ≠ 0)

include hp

/-- Actual `p`-power torsion is Zariski dense in an abelian scheme over an algebraically
closed field in which the prime `p` is nonzero. -/
theorem dense_locus_of_ne_zero : Dense (locus A p) := by
  obtain ⟨B, f, hi, hrange⟩ := closureAbelianScheme_exists_of_ne_zero A p hp
  have hp1 : ((p ^ 1 : ℕ) : K) ≠ 0 := by
    rw [pow_one]
    exact hp
  obtain ⟨gA, hgA⟩ := exists_hasRelativeDimension A
  obtain ⟨gB, hgB⟩ := exists_hasRelativeDimension B
  have hA := natCard_level_eq_of_cubePullback_of_ample
    GroupScheme.fieldCubePullback.{u} GroupScheme.algebraicallyClosedFieldAmpleExistence.{u}
    A gA hgA (p ^ 1) hp1
  have hB := natCard_level_eq_of_cubePullback_of_ample
    GroupScheme.fieldCubePullback.{u} GroupScheme.algebraicallyClosedFieldAmpleExistence.{u}
    B gB hgB (p ^ 1) hp1
  have hbij := levelComparison A B p f hi (hrange ▸ subset_closure) 1
  have hcard := Nat.card_congr (Equiv.ofBijective _ hbij)
  rw [hA, hB, pow_one] at hcard
  have hg : gB = gA := by
    have := Nat.pow_right_injective (Fact.out : p.Prime).two_le hcard
    omega
  subst hg
  have : IsIso (hom f) := fieldEqualDimensionClosedImmersion K B A gB hgB hgA f hi
  rw [dense_iff_closure_eq, ← hrange]
  exact Set.range_eq_univ.mpr (hom f).surjective

end Density

end Langlands.AbelianScheme.Tate.PrimePowerTorsion
