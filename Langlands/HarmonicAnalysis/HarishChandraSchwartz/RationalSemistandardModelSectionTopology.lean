import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSourceModelComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardModelSmoothComparisonProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OrbitSectionTopology
import Langlands.HarmonicAnalysis.TorusMonomialMixedDerivativeBound

/-! # Continuity of the Levi-model change on the orbit-section spaces -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction
open Langlands.HarmonicAnalysis.TorusFourier
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.ModelSectionTopology

universe u uV

variable {F : Type u} [Field F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalInducedT2 rationalInducedNonarchimedean

variable {p : SemistandardSpectralIndex i} (m n : LeviModel p)

local instance modelSectionAffine : IsAffine m.scheme.X.left := by
  have := m.reductive.isAffineHom
  exact isAffine_of_isAffineHom m.scheme.X.hom

local instance modelSectionTopology : TopologicalSpace (rationalPoints m.scheme) :=
  rationalPointTopology F m.scheme.X

local instance parabolicLocallyCompact : LocallyCompactSpace (parabolic p) :=
  (isClosed_parabolic p).locallyCompactSpace

local notation "Torus" m => (Fin (rationalImageRank (LeviModel.scheme m)) → Circle)

omit [LocallyOfFiniteType G.X.hom] in
/-- Each canonical coordinate of a model is evaluation at a point of the literal Levi
subgroup, a lift of a basis vector of the valuation image. -/
theorem exists_unitaryCoordinatePoint (j : Fin (rationalImageRank m.scheme)) :
    ∃ x : levi p, ∀ χ : unitaryUnramifiedCharacters m.normCharacters,
      (m.unitaryCoordinates χ j : ℂ) = (χ.val x : ℂ) := by
  obtain ⟨x, hx⟩ := rationalValuationImageProjection_surjective m.scheme
    ((rationalReductiveValuationBasis m.scheme m.reductive j).toMul)
  refine ⟨m.pointHomeomorph x, fun χ => ?_⟩
  let z := m.unitaryCoordinates χ
  have hχ := m.unitaryCoordinates.symm_apply_apply χ
  rw [← hχ]
  let := (rationalCharacterLattice F m.scheme m.reductive).2
  change (m.unitaryCoordinates (m.unitaryCoordinates.symm z) j : ℂ) =
    (rationalImageCharacterOfCoordinates m.scheme z
      (rationalValuationImageProjection m.scheme
        (m.pointHomeomorph.symm (m.pointHomeomorph x))) : ℂ)
  rw [m.unitaryCoordinates.apply_symm_apply, m.pointHomeomorph.symm_apply_apply, hx]
  exact congrArg (fun c : Circle => (c : ℂ))
    (rationalImageCharacterOfCoordinates_basis m.scheme z j).symm

/-- The coordinates in the model `m` of the unitary unramified character with coordinates `z`
in the model `n`; both models give the same characters of the literal Levi subgroup. -/
def unitaryCoordinateChange (z : Torus n) : Torus m :=
  m.unitaryCoordinates (n.unitaryCharactersEquiv m (n.unitaryCoordinates.symm z))

/-- The coordinate change between two models is an integer monomial map of the tori. -/
theorem unitaryCoordinateChange_eq_monomial :
    ∃ a : Fin (rationalImageRank m.scheme) → Fin (rationalImageRank n.scheme) → ℤ,
      unitaryCoordinateChange m n = finiteTorusMonomial a := by
  classical
  choose x hx using exists_unitaryCoordinatePoint m
  choose a ha using fun j => n.unitaryCoordinates_hasLaurent (x j)
  refine ⟨a, funext fun z => funext fun j => Circle.ext ?_⟩
  calc
    _ = ((n.unitaryCoordinates.symm z).val (x j) : ℂ) := hx j _
    _ = torusCharacter (a j) z := ha j z
    _ = ((finiteTorusMonomial a z) j : ℂ) := by
      rw [torusCharacter]
      exact (map_prod Circle.coeHom (fun k => z k ^ a j k) Finset.univ).symm

variable (d : CompactData p)
  (pi : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))

/-- The compact restriction of an orbit section at an actual unitary unramified character,
before choosing torus coordinates. -/
def compactOrbitValue (q : OrbitSections m pi)
    (χ : unitaryUnramifiedCharacters m.normCharacters) :
    ProductInducedCompactPicture (decomposition p) d.compact pi.obj :=
  let psi := unitaryUnramifiedInclusion m.normCharacters χ
  productInducedCompactEquiv m.normCharacters (decomposition p) d.compact
    (isClosed_parabolic p) d.isCompact m.continuous_normCharacters d.projection_continuous
    (isClosed_radical p) d.factorization psi pi.obj
    (q ⟨IrreducibleAdmissibleRep.twist psi.val.toMonoidHom
      (unramifiedCharacter_isOpen_ker m.normCharacters psi) pi, χ, rfl⟩)

/-- The model change keeps the actual character and the twisted inducing object, so it
keeps the compact restriction. -/
theorem compactOrbitValue_modelChange (q : OrbitSections m pi)
    (χ : unitaryUnramifiedCharacters n.normCharacters) :
    compactOrbitValue n d pi (m.orbitSectionsModelEquiv n pi q) χ =
      compactOrbitValue m d pi q (n.unitaryCharactersEquiv m χ) := rfl

variable (hsm : ModelSmoothComparisonStatement.{u, uV} (F := F) (G := G) (i := i))

/-- In torus coordinates, the compact restriction of the model change of a smooth section is
the compact restriction of the section composed with the coordinate change. -/
theorem compactRestriction_smoothModelChange (v : smoothOrbitSections m d pi)
    (z : Torus n) :
    productInducedSmoothOrbitCompactRestriction (decomposition p) (isClosed_radical p)
        n.normCharacters pi d.compact (isClosed_parabolic p) d.isCompact
        n.continuous_normCharacters d.projection_continuous d.factorization
        n.unitaryCoordinates.toMulEquiv
        (SourceModelComparison.smoothModelChange m n d hsm pi v) z =
      productInducedSmoothOrbitCompactRestriction (decomposition p) (isClosed_radical p)
        m.normCharacters pi d.compact (isClosed_parabolic p) d.isCompact
        m.continuous_normCharacters d.projection_continuous d.factorization
        m.unitaryCoordinates.toMulEquiv v (unitaryCoordinateChange m n z) := by
  change compactOrbitValue n d pi (m.orbitSectionsModelEquiv n pi v.val)
      (n.unitaryCoordinates.symm z) =
    compactOrbitValue m d pi v.val
      (m.unitaryCoordinates.symm (m.unitaryCoordinates
        (n.unitaryCharactersEquiv m (n.unitaryCoordinates.symm z))))
  rw [m.unitaryCoordinates.symm_apply_apply]
  exact compactOrbitValue_modelChange m n d pi v.val _

/-- The level `C^∞(O,P)^{H×H}` of the orbit-section space of a Levi model, with the
seminorm topology of Waldspurger VI.3. -/
abbrev ModelSectionLevel (H : OpenSubgroup (rationalPoints G)) :=
  OrbitSectionLevel m.normCharacters pi m.unitaryCoordinates.toMulEquiv
    (decomposition p) (isClosed_radical p) d.compact (isClosed_parabolic p) d.isCompact
    m.continuous_normCharacters d.projection_continuous d.factorization H

/-- The orbit-section space `C^∞(O,P)` of a Levi model, with the inductive-limit topology of
Waldspurger VI.3. -/
abbrev ModelSectionSpace :=
  OrbitSectionSpace m.normCharacters pi m.unitaryCoordinates.toMulEquiv
    (decomposition p) (isClosed_radical p) d.compact (isClosed_parabolic p) d.isCompact
    m.continuous_normCharacters d.projection_continuous d.factorization

/-- The underlying smooth sections of an element of `ModelSectionSpace`. -/
def ModelSectionSpace.toSections : ModelSectionSpace m d pi →ₗ[ℂ] smoothOrbitSections m d pi :=
  OrbitSectionSpace.toSections m.normCharacters pi m.unitaryCoordinates.toMulEquiv
    (decomposition p) (isClosed_radical p) d.compact (isClosed_parabolic p) d.isCompact
    m.continuous_normCharacters d.projection_continuous d.factorization

/-- The model change on a level: it keeps the action of `H × H`, which only involves the
twisted inducing objects. -/
def levelChange (H : OpenSubgroup (rationalPoints G)) :
    ModelSectionLevel m d pi H →ₗ[ℂ] ModelSectionLevel n d pi H where
  toFun x := ⟨(SourceModelComparison.smoothModelChange m n d hsm pi ⟨x.val, x.2.1⟩).val,
    (SourceModelComparison.smoothModelChange m n d hsm pi ⟨x.val, x.2.1⟩).property,
    fun y => congrArg (m.orbitSectionsModelEquiv n pi) (x.2.2 y)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

set_option maxHeartbeats 800000 in
/-- On each level the model change is bounded for the seminorms
`sup_z |∂_l (ℓ ∘ R q)(z)|`: in torus coordinates it is the pullback along an integer monomial
map, whose mixed derivatives are controlled by derivatives of at most the same order. -/
theorem continuous_levelChange (H : OpenSubgroup (rationalPoints G)) :
    Continuous (levelChange m n d pi hsm H) := by
  classical
  obtain ⟨a, ha⟩ := unitaryCoordinateChange_eq_monomial m n
  refine (OrbitSectionLevel.withSeminorms m.normCharacters pi m.unitaryCoordinates.toMulEquiv
    (decomposition p) (isClosed_radical p) d.compact (isClosed_parabolic p) d.isCompact
    m.continuous_normCharacters d.projection_continuous d.factorization H).continuous_of_isBounded
    (OrbitSectionLevel.withSeminorms n.normCharacters pi n.unitaryCoordinates.toMulEquiv
    (decomposition p) (isClosed_radical p) d.compact (isClosed_parabolic p) d.isCompact
    n.continuous_normCharacters d.projection_continuous d.factorization H) _ ?_
  refine Seminorm.IsBounded.of_real fun i => ?_
  obtain ⟨l, ℓ⟩ := i
  refine ⟨(torusDerivativeLists (J := Fin (rationalImageRank m.scheme)) l.length).image
      (fun l' => (l', ℓ)), (l.map fun k => ∑ j, ‖(a j k : ℂ)‖).prod, fun x => ?_⟩
  set M := ((torusDerivativeLists (J := Fin (rationalImageRank m.scheme)) l.length).image
      (fun l' => (l', ℓ))).sup (OrbitSectionLevel.seminormFamily m.normCharacters pi
        m.unitaryCoordinates.toMulEquiv (decomposition p) (isClosed_radical p) d.compact
        (isClosed_parabolic p) d.isCompact m.continuous_normCharacters d.projection_continuous
        d.factorization H) x with hM
  let v : smoothOrbitSections m d pi := ⟨x.val, x.2.1⟩
  let f := orbitSectionCoefficient m.normCharacters pi m.unitaryCoordinates.toMulEquiv
    (decomposition p) (isClosed_radical p) d.compact (isClosed_parabolic p) d.isCompact
    m.continuous_normCharacters d.projection_continuous d.factorization ℓ v
  have hf : ∀ l' : List (Fin (rationalImageRank m.scheme)), l'.length ≤ l.length →
      ∀ z, ‖torusPartialDerivList l' f.val z‖ ≤ M := by
    intro l' hl' z
    refine (norm_torusPartialDerivList_le_orbitSectionSeminorm m.normCharacters pi
      m.unitaryCoordinates.toMulEquiv (decomposition p) (isClosed_radical p) d.compact
      (isClosed_parabolic p) d.isCompact m.continuous_normCharacters d.projection_continuous
      d.factorization l' ℓ v z).trans ?_
    exact Seminorm.le_finset_sup_apply (p := OrbitSectionLevel.seminormFamily m.normCharacters pi
        m.unitaryCoordinates.toMulEquiv (decomposition p) (isClosed_radical p) d.compact
        (isClosed_parabolic p) d.isCompact m.continuous_normCharacters d.projection_continuous
        d.factorization H) (x := x) (Finset.mem_image_of_mem (fun l'' => (l'', ℓ))
      (mem_torusDerivativeLists (J := Fin (rationalImageRank m.scheme)) l' hl'))
  have hC : 0 ≤ (l.map fun k => ∑ j, ‖(a j k : ℂ)‖).prod :=
    List.prod_nonneg fun c hc => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hc
      exact Finset.sum_nonneg fun j _ => norm_nonneg _
  change orbitSectionSeminorm n.normCharacters pi n.unitaryCoordinates.toMulEquiv
      (decomposition p) (isClosed_radical p) d.compact (isClosed_parabolic p) d.isCompact
      n.continuous_normCharacters d.projection_continuous d.factorization (l, ℓ)
      (SourceModelComparison.smoothModelChange m n d hsm pi v) ≤ _
  refine (orbitSectionSeminorm_le_iff _ _ _ _ _ _ _ _ _ _ _ l ℓ _
    (mul_nonneg hC (apply_nonneg _ _))).mpr fun z => ?_
  have hfun : (fun y => ℓ (productInducedSmoothOrbitCompactRestriction (decomposition p)
      (isClosed_radical p) n.normCharacters pi d.compact (isClosed_parabolic p) d.isCompact
      n.continuous_normCharacters d.projection_continuous d.factorization
      n.unitaryCoordinates.toMulEquiv
      (SourceModelComparison.smoothModelChange m n d hsm pi v) y)) =
      f.val ∘ finiteTorusMonomial a := by
    funext y
    have h1 := compactRestriction_smoothModelChange m n d pi hsm v y
    have h2 := congrArg (productInducedSmoothOrbitCompactRestriction (decomposition p)
        (isClosed_radical p) m.normCharacters pi d.compact (isClosed_parabolic p) d.isCompact
        m.continuous_normCharacters d.projection_continuous d.factorization
        m.unitaryCoordinates.toMulEquiv v) (congrFun ha y)
    exact congrArg ℓ (h1.trans h2)
  rewrite [hfun]
  exact norm_torusPartialDerivList_comp_monomial_le a l f M hf z

/-- The model change `C^∞(O,P)` for `m` → `C^∞(O,P)` for `n`, as a linear map. -/
def sectionChange : ModelSectionSpace m d pi →ₗ[ℂ] ModelSectionSpace n d pi where
  toFun v := SourceModelComparison.smoothModelChange m n d hsm pi v
  map_add' v w := map_add (SourceModelComparison.smoothModelChange m n d hsm pi) v w
  map_smul' c v := map_smul (SourceModelComparison.smoothModelChange m n d hsm pi) c v

/-- The model change is continuous for the inductive-limit topologies of VI.3. -/
def sectionChangeCLM : ModelSectionSpace m d pi →L[ℂ] ModelSectionSpace n d pi :=
  OrbitSectionSpace.mkCLM m.normCharacters pi m.unitaryCoordinates.toMulEquiv
    (decomposition p) (isClosed_radical p) d.compact (isClosed_parabolic p) d.isCompact
    m.continuous_normCharacters d.projection_continuous d.factorization
    (sectionChange m n d pi hsm) fun H => by
      have hcomp : (sectionChange m n d pi hsm) ∘ OrbitSectionSpace.ofLevel m.normCharacters pi
          m.unitaryCoordinates.toMulEquiv (decomposition p) (isClosed_radical p) d.compact
          (isClosed_parabolic p) d.isCompact m.continuous_normCharacters
          d.projection_continuous d.factorization H.1 =
          OrbitSectionSpace.ofLevel n.normCharacters pi n.unitaryCoordinates.toMulEquiv
            (decomposition p) (isClosed_radical p) d.compact (isClosed_parabolic p) d.isCompact
            n.continuous_normCharacters d.projection_continuous d.factorization H.1 ∘
            levelChange m n d pi hsm H.1 :=
        funext fun _ => rfl
      rw [hcomp]
      exact (OrbitSectionSpace.continuous_ofLevel n.normCharacters pi
        n.unitaryCoordinates.toMulEquiv (decomposition p) (isClosed_radical p) d.compact
        (isClosed_parabolic p) d.isCompact n.continuous_normCharacters d.projection_continuous
        d.factorization H).comp (continuous_levelChange m n d pi hsm H.1)

/-- The continuous model change has the sections of `smoothModelChange`. -/
theorem toSections_sectionChangeCLM (v : ModelSectionSpace m d pi) :
    ModelSectionSpace.toSections n d pi (sectionChangeCLM m n d pi hsm v) =
      SourceModelComparison.smoothModelChange m n d hsm pi
        (ModelSectionSpace.toSections m d pi v) :=
  rfl

end Langlands.HarishChandraSchwartz.RationalSemistandard.ModelSectionTopology
