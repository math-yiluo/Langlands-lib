import Langlands.Covering.KazhdanPatterson.HeisenbergStoneVonNeumann
import Langlands.Covering.KazhdanPatterson.TorusRadical
import Langlands.Topology.ComplexCharacterExtension
import Langlands.GroupTheory.MaximalCommutativeSubgroup

/-! # Genuine representations of the torus cover

Kazhdan–Patterson, §0.3. For the cocycle extension `TorusCover H c` of the diagonal group
`Fin r → U` by a finite cyclic group `A`, with finite quotient of the diagonal group by the
commutator radical `torusRadical H c`:

* the torus cover is of Heisenberg type, with the coefficients `A` as the cyclic subgroup;
* the inverse image of a maximal isotropic subgroup `T` is a Lagrangian subgroup, and maximal
  isotropic subgroups exist;
* a character of the centre extends to the inverse image of a maximal isotropic `T`;
* for `T` maximal isotropic and a character `ω'` of the inverse image of `T` that is injective on
  `A`, the induced representation `π_{ω,ω',T}` is irreducible, the centre acts on it through
  `ω'`, every irreducible representation on which the centre acts through `ω'` is isomorphic to
  it, and its isomorphism class depends only on the restriction of `ω'` to the centre.

The proofs apply the Stone–von Neumann theorem for groups of Heisenberg type; the
classification of the irreducible representations with a given central character is derived,
not stated in the source.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Subgroup Representation Langlands.Clifford Langlands.Weil.InductionSemisimplicity
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u v uV

variable {r : ℕ} {U : Type u} {A : Type v} [CommGroup U] [CommGroup A] (H : U →* U →* A) (c : ℤ)

/-- Kazhdan–Patterson, §0.3: if `A` is finite and cyclic and the commutator radical has finite
index in the diagonal group, the torus cover is of Heisenberg type, with the coefficients as the
cyclic subgroup. -/
theorem torusCover_isHeisenbergType [Finite A] [IsCyclic A]
    (hfin : Finite ((Fin r → U) ⧸ torusRadical H c)) :
    IsHeisenbergType (inl (torusCocycle (r := r) H c)).range where
  le_center := by
    rintro _ ⟨a, rfl⟩
    exact CentralTwoCocycle.inl_mem_center _ a
  isCyclic := isCyclic_of_surjective _ (inl (torusCocycle (r := r) H c)).rangeRestrict_surjective
  finite := Finite.of_surjective _ (inl (torusCocycle (r := r) H c)).rangeRestrict_surjective
  commutator_mem x y := ⟨_, (torusCover_commutator H c x y).symm⟩
  finite_quotient := by
    have hker : center (TorusCover (r := r) H c) =
        ((QuotientGroup.mk' (torusRadical H c)).comp (projection (torusCocycle H c))).ker := by
      rw [torusCover_center_eq, ← MonoidHom.comap_ker, QuotientGroup.ker_mk']
    rw [hker]
    exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective
      ((QuotientGroup.mk' (torusRadical H c)).comp (projection (torusCocycle (r := r) H c)))
      ((QuotientGroup.mk'_surjective _).comp (projection_surjective _))).symm.toEquiv

variable {H c}

/-- Kazhdan–Patterson, §0.3: the inverse image of a maximal isotropic subgroup of the diagonal
group is a Lagrangian subgroup of the torus cover. -/
theorem isLagrangian_comap_of_maximal {T : Subgroup (Fin r → U)}
    (hT : Maximal (IsTorusIsotropic H c) T) :
    IsLagrangian (T.comap (projection (torusCocycle (r := r) H c))) :=
  (Langlands.GroupTheory.isMaximalCommutative_iff_centralizer_eq _).mp
    ((torusCover_maximalAbelian_iff H c _).mpr ⟨T, hT, rfl⟩)

/-- The centre of the torus cover lies in the inverse image of every maximal isotropic
subgroup. -/
theorem center_le_comap_of_maximal {T : Subgroup (Fin r → U)}
    (hT : Maximal (IsTorusIsotropic H c) T) :
    center (TorusCover (r := r) H c) ≤ T.comap (projection (torusCocycle H c)) :=
  (isLagrangian_comap_of_maximal hT).center_le

/-- The coefficients lie in the inverse image of every subgroup of the diagonal group. -/
theorem inl_mem_comap (T : Subgroup (Fin r → U)) (a : A) :
    inl (torusCocycle (r := r) H c) a ∈ T.comap (projection (torusCocycle H c)) :=
  T.one_mem

variable (H c) in
/-- Kazhdan–Patterson, §0.3: if `A` is finite and cyclic and the commutator radical has finite
index, maximal isotropic subgroups of the diagonal group exist. -/
theorem exists_maximal_isTorusIsotropic [Finite A] [IsCyclic A]
    (hfin : Finite ((Fin r → U) ⧸ torusRadical H c)) :
    ∃ T : Subgroup (Fin r → U), Maximal (IsTorusIsotropic H c) T := by
  obtain ⟨S, hS⟩ := exists_isLagrangian (torusCover_isHeisenbergType H c hfin)
  obtain ⟨T, hT, -⟩ :=
    (torusCover_maximalAbelian_iff H c S).mp
      ((Langlands.GroupTheory.isMaximalCommutative_iff_centralizer_eq S).mpr hS)
  exact ⟨T, hT⟩

/-- Kazhdan–Patterson, §0.3: a character of the centre of the torus cover extends to the inverse
image of a maximal isotropic subgroup. -/
theorem exists_extension_of_maximal {T : Subgroup (Fin r → U)}
    (hT : Maximal (IsTorusIsotropic H c) T) (ω : center (TorusCover (r := r) H c) →* ℂˣ) :
    ∃ ω' : T.comap (projection (torusCocycle H c)) →* ℂˣ,
      ω'.comp (Subgroup.inclusion (center_le_comap_of_maximal hT)) = ω := by
  let L := T.comap (projection (torusCocycle (r := r) H c))
  have hab : IsMulCommutative L :=
    le_centralizer_iff_isMulCommutative.mp (isLagrangian_comap_of_maximal hT).le_centralizer
  let _ : CommGroup L := { (inferInstance : Group L) with mul_comm := mul_comm' }
  let _ : CommGroup (center (TorusCover (r := r) H c)) :=
    { (inferInstance : Group (center (TorusCover (r := r) H c))) with mul_comm := mul_comm' }
  obtain ⟨χ, hχ⟩ := Langlands.Topology.exists_complex_character_extension
    (A := center (TorusCover (r := r) H c)) (B := L)
    (Subgroup.inclusion (center_le_comap_of_maximal hT))
    (Subgroup.inclusion_injective (center_le_comap_of_maximal hT)) ω
  exact ⟨χ, hχ⟩

/-- Kazhdan–Patterson, §0.3: the representation `π_{ω,ω',T}` of the torus cover, induced from a
character `ω'` of the inverse image of a subgroup `T` of the diagonal group (the Stone–von
Neumann representation of that inverse image, that is, the Library's
`Langlands.FiniteRep.characterCoind` of `ω'`). -/
abbrev torusCoverInducedRepresentation (T : Subgroup (Fin r → U))
    (ω' : T.comap (projection (torusCocycle (r := r) H c)) →* ℂˣ) :
    Representation ℂ (TorusCover (r := r) H c)
      (coindV (T.comap (projection (torusCocycle (r := r) H c))).subtype
        (characterRepresentation ω')) :=
  stoneVonNeumannRepresentation _ ω'

/-- For `T` maximal isotropic, a central element acts on `π_{ω,ω',T}` through `ω'`. -/
theorem torusCoverInducedRepresentation_apply_of_mem_center {T : Subgroup (Fin r → U)}
    (hT : Maximal (IsTorusIsotropic H c) T)
    (ω' : T.comap (projection (torusCocycle (r := r) H c)) →* ℂˣ)
    {z : TorusCover (r := r) H c} (hz : z ∈ center (TorusCover (r := r) H c))
    (f : coindV (T.comap (projection (torusCocycle (r := r) H c))).subtype
      (characterRepresentation ω')) :
    torusCoverInducedRepresentation T ω' z f =
      (ω' ⟨z, center_le_comap_of_maximal hT hz⟩ : ℂ) • f :=
  stoneVonNeumannRepresentation_apply_of_mem_center ω' hz _ f

variable [Finite A] [IsCyclic A] (hfin : Finite ((Fin r → U) ⧸ torusRadical H c))
  {T : Subgroup (Fin r → U)} (hT : Maximal (IsTorusIsotropic H c) T)
  (ω' : T.comap (projection (torusCocycle (r := r) H c)) →* ℂˣ)
  (hω' : Function.Injective fun a : A => ω' ⟨inl (torusCocycle H c) a, inl_mem_comap T a⟩)

include hfin hT hω'

/-- Genuineness of `ω'` in the form used for groups of Heisenberg type. -/
theorem injective_comp_inclusion_of_maximal :
    Function.Injective (ω'.comp (Subgroup.inclusion
      ((torusCover_isHeisenbergType H c hfin).le_of_isLagrangian
        (isLagrangian_comap_of_maximal hT)))) := by
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ h
  exact Subtype.ext (congrArg (inl (torusCocycle H c)) (hω' h))

/-- Kazhdan–Patterson, §0.3 ("By an analogue of Mackey's criterion `(π_{ω,ω',H}, V)` is
irreducible"): for `T` maximal isotropic and `ω'` injective on the coefficients, `π_{ω,ω',T}`
is irreducible. -/
theorem isIrreducible_torusCoverInducedRepresentation :
    (torusCoverInducedRepresentation T ω').IsIrreducible :=
  isIrreducible_stoneVonNeumannRepresentation (torusCover_isHeisenbergType H c hfin)
    (isLagrangian_comap_of_maximal hT) ω' (injective_comp_inclusion_of_maximal hfin hT ω' hω')

/-- For `T` maximal isotropic and `ω'` injective on the coefficients, every irreducible
representation of the torus cover on which the centre acts through `ω'` is isomorphic to
`π_{ω,ω',T}`. -/
theorem nonempty_equiv_torusCoverInducedRepresentation {V : Type uV} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ (TorusCover (r := r) H c) V) (hπi : π.IsIrreducible)
    (hπ : ∀ (z : TorusCover (r := r) H c) (hz : z ∈ center (TorusCover (r := r) H c)) (v : V),
      π z v = (ω' ⟨z, center_le_comap_of_maximal hT hz⟩ : ℂ) • v) :
    Nonempty (π.Equiv (torusCoverInducedRepresentation T ω')) :=
  nonempty_equiv_stoneVonNeumannRepresentation (torusCover_isHeisenbergType H c hfin)
    (isLagrangian_comap_of_maximal hT) ω' (injective_comp_inclusion_of_maximal hfin hT ω' hω')
    π hπi hπ

/-- Kazhdan–Patterson, §0.3 ("Its class does not depend on the choice of `ω'`", "it does not
depend on the choice of `H`"): for maximal isotropic `T`, `T'` and characters `ω'`, `ω''` of the
inverse images that agree on the centre, with `ω'` injective on the coefficients,
`π_{ω,ω'',T'} ≅ π_{ω,ω',T}`. -/
theorem nonempty_equiv_torusCoverInducedRepresentation_of_maximal
    {T' : Subgroup (Fin r → U)} (hT' : Maximal (IsTorusIsotropic H c) T')
    (ω'' : T'.comap (projection (torusCocycle (r := r) H c)) →* ℂˣ)
    (hω : ∀ (z : TorusCover (r := r) H c) (hz : z ∈ center (TorusCover (r := r) H c)),
      ω'' ⟨z, center_le_comap_of_maximal hT' hz⟩ = ω' ⟨z, center_le_comap_of_maximal hT hz⟩) :
    Nonempty ((torusCoverInducedRepresentation T' ω'').Equiv
      (torusCoverInducedRepresentation T ω')) :=
  nonempty_equiv_stoneVonNeumannRepresentation_of_isLagrangian
    (torusCover_isHeisenbergType H c hfin) (isLagrangian_comap_of_maximal hT) ω'
    (injective_comp_inclusion_of_maximal hfin hT ω' hω') (isLagrangian_comap_of_maximal hT')
    ω'' hω

end Langlands.KazhdanPatterson
