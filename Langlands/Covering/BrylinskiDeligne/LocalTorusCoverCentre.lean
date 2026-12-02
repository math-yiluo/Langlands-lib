import Langlands.Covering.BrylinskiDeligne.LocalTorusCover
import Langlands.Covering.BrylinskiDeligne.LocalTorusCoverCentreStatement
import Langlands.Covering.BrylinskiDeligne.TorusCoverCentre
import Langlands.KTheory.HilbertNormResidueLocalLawsProof

/-!
# The centre of the n-fold cover of a split torus over a nonarchimedean local field

For a nonarchimedean local field `F` containing a primitive `n`-th root of unity, a split torus
`T` over `F` and a bisector `D` of a quadratic form `Q` on its cocharacter lattice `Y`, the
centre of the covering torus `LocalTorusCover.Cover hζ hT D` is the preimage of the image of
`T_{Q,n}(F) → T(F)`, where `T_{Q,n}` is a split torus with cocharacter lattice
`Y_{Q,n} = {y : B_Q(y, Y) ⊆ nℤ}`.

* `hilbertNormResidue_left_eq_one_iff` shows that the left kernel of the Hilbert symbol `(·, ·)ₙ` is the
  group of `n`-th powers, from the nondegeneracy in `hilbertNormResidue_localLaws`.
* `center_eq_comap_range` and `map_center_eq_range` identify the centre with the preimage of the image
  of `T_{Q,n}(F)` in `T(F)`, and its image in `T(F)` is that image, for every realization of
  `Y_{Q,n}` by a split torus.
* `mem_center_of_mem_congruenceLattice` shows that every lift of `y(a)` with `y ∈ Y_{Q,n}` is central.
* `center_eq_range_inl_sup_closure` gives the generators of the centre as `μₙ(F)` and the elements
  `s(y(a))` of the distinguished section, `y ∈ Y_{Q,n}`, `a ∈ Fˣ`.
* `localTorusCoverCentreStatement_holds` collects the four clause theorems to prove the proposition
  `LocalTorusCoverCentreStatement` of the module
  `Langlands.Covering.BrylinskiDeligne.LocalTorusCoverCentreStatement`.

The proofs specialize the centre of a tensor-symbol cover
(`center_eq_comap_range_of_isPrimitiveRoot`) to the Hilbert symbol.

Gan–Gao, *The Langlands–Weissman program for Brylinski–Deligne extensions*,
Astérisque 398 (2018), §§3.3–3.4, printed pp. 205–206. Weissman,
*Metaplectic tori over local fields*, Pacific J. Math. 241 (2009), the sequence following
Proposition 3.2 and Proposition 4.1, printed pp. 177–178.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Covering.BrylinskiDeligne.LocalTorusCover

open KTheory Langlands.GaloisCohomology

attribute [local instance] TorusSymbol.coefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)

/-- The left kernel of the Hilbert symbol of degree `n` is the group of `n`-th powers.
Thus `(a, b)ₙ = 1` for every `b` if and only if `a` is an `n`-th power. -/
theorem hilbertNormResidue_left_eq_one_iff (a : Fˣ) :
    (∀ b : Fˣ, hilbertNormResidue hζ a b = 1) ↔ ∃ c : Fˣ, c ^ n = a := by
  constructor
  · intro h
    obtain ⟨-, hinj, -⟩ := hilbertNormResidue_localLaws hζ
    have hq : pairingOnUnitPowerQuotient n (hilbertNormResiduePairing hζ)
        (a : UnitsModPow F n) = 1 := by
      apply MonoidHom.ext
      intro x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective x
      exact h b
    have ha : (a : UnitsModPow F n) = 1 := hinj (hq.trans (map_one _).symm)
    exact mem_unitsPow.mp ((QuotientGroup.eq_one_iff a).mp ha)
  · rintro ⟨c, rfl⟩ b
    have h : hilbertNormResiduePairing hζ (c ^ n) b = 1 := by
      rw [map_pow, MonoidHom.pow_apply]
      exact Subtype.ext (hilbertNormResiduePairing hζ c b).property
    exact h

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsSplitTorus T.toGrp)
  {Q : QuadraticForm ℤ (cocharacterLattice T)} (D : Bisector Q) {m : ℕ}
  (R : CocharacterSublatticeRealization (congruenceLattice (polarization Q) n) m)

/-- **The centre of the covering torus.** It is the preimage of the image of
`T_{Q,n}(F) → T(F)`, for every split torus `T_{Q,n}` realizing the lattice `Y_{Q,n}`. -/
theorem center_eq_comap_range :
    Subgroup.center (Cover hζ hT D) =
      (rationalPoints.map (CommGroupScheme.groupHom R.hom)).range.comap
        (groupExtension hζ hT D).rightHom := by
  obtain ⟨ζ, hprim⟩ := id hζ
  exact center_eq_comap_range_of_isPrimitiveRoot hT (hilbertPairing hζ) n D (NeZero.pos n)
    ((mem_primitiveRoots (NeZero.pos n)).mp hprim)
    (fun a b => (hilbertNormResidueSteinbergSymbol hζ).swap a b)
    (hilbertNormResidue_left_eq_one_iff hζ) R

/-- The image of the centre of the covering torus in `T(F)` is the image of
`T_{Q,n}(F) → T(F)`. -/
theorem map_center_eq_range :
    (Subgroup.center (Cover hζ hT D)).map (groupExtension hζ hT D).rightHom =
      (rationalPoints.map (CommGroupScheme.groupHom R.hom)).range := by
  obtain ⟨ζ, hprim⟩ := id hζ
  exact map_center_eq_range_of_isPrimitiveRoot hT (hilbertPairing hζ) n D (NeZero.pos n)
    ((mem_primitiveRoots (NeZero.pos n)).mp hprim)
    (fun a b => (hilbertNormResidueSteinbergSymbol hζ).swap a b)
    (hilbertNormResidue_left_eq_one_iff hζ) R

/-- A lift of the evaluated cocharacter `y(a)` is central when `y` lies in `Y_{Q,n}`. -/
theorem mem_center_of_mem_congruenceLattice {y : cocharacterLattice T}
    (hy : y ∈ congruenceLattice (polarization Q) n) (a : Fˣ) (e : Cover hζ hT D)
    (he : (groupExtension hζ hT D).rightHom e = TorusSymbol.cocharacterPoint y a) :
    e ∈ Subgroup.center (Cover hζ hT D) := by
  rw [center_eq_comap_range hζ hT D
    (congruenceTorus hT n Q (NeZero.pos n)), Subgroup.mem_comap, he,
    range_eq_cocharacterValueSubgroup]
  exact Subgroup.subset_closure ⟨y, hy, a, rfl⟩

/-- **Generators of the centre.** The centre of the covering torus is generated by `μₙ(F)` and
the elements `s(y(a))` of the distinguished section `sectionMap`, for `y ∈ Y_{Q,n}` and
`a ∈ Fˣ`. -/
theorem center_eq_range_inl_sup_closure :
    Subgroup.center (Cover hζ hT D) =
      (groupExtension hζ hT D).inl.range ⊔
        Subgroup.closure {e | ∃ y ∈ congruenceLattice (polarization Q) n, ∃ a : Fˣ,
          sectionMap hζ hT D (TorusSymbol.cocharacterPoint y a) = e} := by
  have himage : cocharacterValueSubgroup (congruenceLattice (polarization Q) n) =
      (Subgroup.closure {e | ∃ y ∈ congruenceLattice (polarization Q) n, ∃ a : Fˣ,
          sectionMap hζ hT D (TorusSymbol.cocharacterPoint y a) = e}).map
        (groupExtension hζ hT D).rightHom := by
    rw [MonoidHom.map_closure, cocharacterValueSubgroup]
    congr 1
    ext p
    constructor
    · rintro ⟨y, hy, a, rfl⟩
      exact ⟨_, ⟨y, hy, a, rfl⟩, rightHom_sectionMap hζ hT D _⟩
    · rintro ⟨_, ⟨y, hy, a, rfl⟩, rfl⟩
      exact ⟨y, hy, a, (rightHom_sectionMap hζ hT D _).symm⟩
  rw [center_eq_comap_range hζ hT D (congruenceTorus hT n Q (NeZero.pos n)),
    range_eq_cocharacterValueSubgroup, himage, Subgroup.comap_map_eq,
    ← (groupExtension hζ hT D).range_inl_eq_ker_rightHom, sup_comm]

end Langlands.Covering.BrylinskiDeligne.LocalTorusCover

namespace Langlands.Covering.BrylinskiDeligne

open LocalTorusCover

/-- **The centre of the covering torus over a nonarchimedean local field.**
`LocalTorusCoverCentreStatement` follows from `hilbertNormResidue_left_eq_one_iff`,
`center_eq_comap_range` and `map_center_eq_range`, and `mem_center_of_mem_congruenceLattice`. -/
theorem localTorusCoverCentreStatement_holds : LocalTorusCoverCentreStatement.{u} := by
  intro F _ _ _ _ n _ hζ
  refine ⟨hilbertNormResidue_left_eq_one_iff hζ, fun {_} hT {_} D => ⟨fun R => ?_, ?_⟩⟩
  · exact ⟨center_eq_comap_range hζ hT D R, map_center_eq_range hζ hT D R⟩
  · intro y hy a e he
    exact mem_center_of_mem_congruenceLattice hζ hT D hy a e he

end Langlands.Covering.BrylinskiDeligne
