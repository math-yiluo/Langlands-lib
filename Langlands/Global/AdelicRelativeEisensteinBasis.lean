import Langlands.Analysis.Meromorphic.RootFactorization
import Langlands.Global.AdelicCharacterParameterPullback
import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.Global.AdelicEisensteinRegularRegion
import Langlands.Global.AdelicIntertwiningParameterShift
import Langlands.Global.AdelicSymmetricFamilyDensity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # The relative-series basis in the constant term of an Eisenstein series

On the common convergence region, expand each full-source Bruhat term of the
constant-term formula in a fixed basis of inducing functions. Subtracting those
relative series leaves the sum over the complementary Bruhat terms. This is the
finite-dimensional step in Delorme §4.1, (4.1)–(4.4). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic

variable {F : Type u} [Field F] [NumberField F]
  {G Q Q' : GroupScheme (Spec (CommRingCat.of F))}
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "Fun" => AdelicGroupPoints F G → ℂ

/-- The term at a chosen representative of the rational right coset
`Q'(F) γ` in `Q(F)`, evaluated with the Iwasawa height for `Q'`. -/
def relativeEisensteinTerm (eQ : Q' ⟶ Q) (q : Q ⟶ G)
    (hQ' : IsIwasawaCompact (eQ ≫ q) K) (ψ : Fun) (mu : ComplexCharacterParameter F Q')
    (g : AdelicGroupPoints F G) (d : RelativeRationalCosets F (eQ ≫ q) q) : ℂ :=
  hQ'.parameterTwist ψ mu (((Quotient.out d : rationalImage F q) : AdelicGroupPoints F G) * g)

/-- The relative Eisenstein sum with inducing function `ψ` and parameter `μ` over
`Q'(F) \ Q(F)`. This is the defining sum in its convergence region. -/
def relativeEisensteinSeries (eQ : Q' ⟶ Q) (q : Q ⟶ G)
    (hQ' : IsIwasawaCompact (eQ ≫ q) K) (ψ : Fun) (mu : ComplexCharacterParameter F Q')
    (g : AdelicGroupPoints F G) : ℂ :=
  ∑' d, relativeEisensteinTerm eQ q hQ' ψ mu g d

/-- The relative series of an element of a finite-dimensional submodule is the linear
combination of the relative series of its basis vectors, where each basis series is
summable. The coefficients are the coordinates in `Module.finBasis`. -/
theorem relativeEisensteinSeries_eq_sum_finBasis (eQ : Q' ⟶ Q) (q : Q ⟶ G)
    (hQ' : IsIwasawaCompact (eQ ≫ q) K) (B : Submodule ℂ Fun) [FiniteDimensional ℂ B]
    (v : B) (mu : ComplexCharacterParameter F Q') (g : AdelicGroupPoints F G)
    (hsum : ∀ j, Summable
      (relativeEisensteinTerm eQ q hQ' (Module.finBasis ℂ B j : Fun) mu g)) :
    relativeEisensteinSeries eQ q hQ' (v : Fun) mu g =
      ∑ j, (Module.finBasis ℂ B).equivFun v j *
        relativeEisensteinSeries eQ q hQ' (Module.finBasis ℂ B j : Fun) mu g := by
  let b := Module.finBasis ℂ B
  change _ = ∑ j, b.equivFun v j * relativeEisensteinSeries eQ q hQ' (b j : Fun) mu g
  have hv (y : AdelicGroupPoints F G) :
      ∑ j, b.equivFun v j * (b j : Fun) y = (v : Fun) y := by
    simpa only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      using congrArg (fun z : B => (z : Fun) y) (b.sum_equivFun v)
  have hterm (d : RelativeRationalCosets F (eQ ≫ q) q) :
      relativeEisensteinTerm eQ q hQ' (v : Fun) mu g d =
        ∑ j, b.equivFun v j * relativeEisensteinTerm eQ q hQ' (b j : Fun) mu g d := by
    simp only [relativeEisensteinTerm, IsIwasawaCompact.parameterTwist]
    rw [← hv, Finset.sum_mul]
    simp only [mul_assoc]
  unfold relativeEisensteinSeries
  simp_rw [hterm]
  rw [Summable.tsum_finsetSum]
  · simp only [tsum_mul_left]
  · exact fun j _ => (hsum j).mul_left (b.equivFun v j)

section ParameterShift

variable [IsAffine G.X.left] [IsAffine Q.X.left] [IsAffine Q'.X.left]
  (eQ : Q' ⟶ Q) (q : Q ⟶ G)
  [IsClosedImmersion q.hom.hom.left] [IsClosedImmersion (eQ ≫ q).hom.hom.left]
  (hQ : IsIwasawaCompact q K) (hQ' : IsIwasawaCompact (eQ ≫ q) K)

/-- A parameter of `Q` acts on the relative series by its `Q`-height factor.
Each coset representative lies in the rational image of `Q`, where this
height is invariant under left translation. -/
theorem relativeEisensteinSeries_add_parameterRestrict
    (ψ : Fun) (mu : ComplexCharacterParameter F Q') (nu : ComplexCharacterParameter F Q)
    (g : AdelicGroupPoints F G) :
    relativeEisensteinSeries eQ q hQ' ψ (mu + parameterRestrict eQ nu) g =
      hQ.heightPower nu g * relativeEisensteinSeries eQ q hQ' ψ mu g := by
  have hterm (d : RelativeRationalCosets F (eQ ≫ q) q) :
      relativeEisensteinTerm eQ q hQ' ψ (mu + parameterRestrict eQ nu) g d =
        hQ.heightPower nu g * relativeEisensteinTerm eQ q hQ' ψ mu g d := by
    let y := (Quotient.out d : rationalImage F q)
    obtain ⟨x, hx⟩ := y.property
    have hy : (y : AdelicGroupPoints F G) = map F Q G q (rational F Q x) := hx.symm
    have hheight : hQ.heightPower nu ((y : AdelicGroupPoints F G) * g) = hQ.heightPower nu g := by
      rw [hy, hQ.heightPower_rational_mul]
    change hQ'.parameterTwist ψ (mu + parameterRestrict eQ nu) ((y : AdelicGroupPoints F G) * g) =
      hQ.heightPower nu g * hQ'.parameterTwist ψ mu ((y : AdelicGroupPoints F G) * g)
    simp only [IsIwasawaCompact.parameterTwist, hQ'.heightPower_add',
      hQ.heightPower_restrict eQ hQ' nu, hheight]
    ac_rfl
  unfold relativeEisensteinSeries
  simp_rw [hterm]
  rw [tsum_mul_left]

/-- The parameter shift of the relative series holds on the common holomorphy
domain of a continuation and its translate. The open agreement region is
assumed to be preserved by the given shift. -/
theorem relativeEisensteinSeriesContinuation_add_parameterRestrict
    (ψ : Fun) (H : ComplexCharacterParameter F Q' → Fun)
    (D : Set (ComplexCharacterParameter F Q'))
    (hH : ∀ g, IsMeromorphicInCoordinatesOn (fun mu => H mu g) D)
    {n : ℕ} (chart : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F Q')
    (O : Set (Fin n → ℂ)) (hO : IsOpen O) (hne : O.Nonempty)
    (hregular : ∀ s ∈ O, chart s ∈ D → H (chart s) = relativeEisensteinSeries eQ q hQ' ψ (chart s))
    (nu : ComplexCharacterParameter F Q)
    (hshift : ∀ s ∈ O, s + chart.symm (parameterRestrict eQ nu) ∈ O)
    (mu : ComplexCharacterParameter F Q') (hmu : mu ∈ D)
    (hmunu : mu + parameterRestrict eQ nu ∈ D) (g : AdelicGroupPoints F G) :
    H (mu + parameterRestrict eQ nu) g = hQ.heightPower nu g * H mu g := by
  let : FiniteDimensional ℂ (ComplexCharacterParameter F Q') := (hH g).1
  have hright : IsMeromorphicInCoordinatesOn (fun mu => hQ.heightPower nu g * H mu g) D := by
    simpa only [Set.univ_inter, Pi.mul_def] using
      (Langlands.Analysis.Meromorphic.isMeromorphicInCoordinatesOn_const (hQ.heightPower nu g)).mul
        (hH g)
  have hleft := (hH g).comp_add_const (parameterRestrict eQ nu)
  have heq := hleft.eqOn_of_eqOn_open hright chart hO hne (fun s hs => by
    have hmap : chart (s + chart.symm (parameterRestrict eQ nu)) =
        chart s + parameterRestrict eQ nu := by simp
    have hsD : chart s ∈ D := hs.2.2
    have htD : chart (s + chart.symm (parameterRestrict eQ nu)) ∈ D := by
      rw [hmap]
      exact hs.2.1
    change H (chart s + parameterRestrict eQ nu) g = hQ.heightPower nu g * H (chart s) g
    rw [← hmap, hregular _ (hshift s hs.1) htD, hmap, hregular _ hs.1 hsD]
    exact relativeEisensteinSeries_add_parameterRestrict eQ q hQ hQ' ψ (chart s) nu g)
  exact heq ⟨hmunu, hmu⟩

end ParameterShift

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Global

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints
  Langlands.Analysis.Meromorphic
open scoped Classical

section ImaginaryShift

variable {F : Type} [Field F] [NumberField F]
  {G Q Q' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffine Q.X.left] [IsAffine Q'.X.left]
  {K : Subgroup (AdelicGroupPoints F G)} (eQ : Q' ⟶ Q) (q : Q ⟶ G)
  [IsClosedImmersion q.hom.hom.left] [IsClosedImmersion (eQ ≫ q).hom.hom.left]
  (hQ : IsIwasawaCompact q K) (hQ' : IsIwasawaCompact (eQ ≫ q) K)

omit [NumberField F] [IsAffine Q.X.left] [IsAffine Q'.X.left] in
private theorem parameterRestrict_imaginary (y : RealCharacterParameter F Q) :
    parameterRestrict eQ (imaginaryParameter F Q y) =
      imaginaryParameter F Q' (realCharacterParameterPullback eQ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul r χ => rfl
  | add y z hy hz => simp only [map_add, hy, hz]

/-- Imaginary parameters of `Q` give a real subspace of the relative-series
parameter coordinates when restriction from `Q` to `Q'` is injective. On that
subspace the imaginary-axis continuation satisfies the height shift law and
is pointwise continuous in all the real coordinates. -/
theorem exists_relativeEisensteinSeries_imaginaryShift
    {n m : ℕ} (eReal : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F Q')
    (hinj : Function.Injective (realCharacterParameterPullback (F := F) eQ))
    (ψ : AdelicGroupPoints F G → ℂ)
    (H : ComplexCharacterParameter F Q' → AdelicGroupPoints F G → ℂ)
    (D : Set (ComplexCharacterParameter F Q'))
    (hH : ∀ g, IsMeromorphicInCoordinatesOn (fun mu => H mu g) D)
    (hD : Set.range (imaginaryParameter F Q') ⊆ D)
    (chart : (Fin m → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F Q')
    (O : Set (Fin m → ℂ)) (hO : IsOpen O) (hne : O.Nonempty)
    (hregular : ∀ s ∈ O, chart s ∈ D →
      H (chart s) = relativeEisensteinSeries eQ q hQ' ψ (chart s))
    (hshift : ∀ y : RealCharacterParameter F Q, ∀ s ∈ O,
      s + chart.symm (parameterRestrict eQ (imaginaryParameter F Q y)) ∈ O) :
    ∃ (V : Submodule ℝ (Fin n → ℝ)) (L : V →ₗ[ℝ] RealCharacterParameter F Q),
      Function.Surjective L ∧
        (∀ (v : V) x g, H (imaginaryParameter F Q' (eReal (x + v.val))) g =
          hQ.heightPower (imaginaryParameter F Q (L v)) g *
            H (imaginaryParameter F Q' (eReal x)) g) ∧
        (∀ g, Continuous fun x => H (imaginaryParameter F Q' (eReal x)) g) := by
  let pull := realCharacterParameterPullback (F := F) eQ
  let lift := eReal.symm.toLinearMap.comp pull
  let equiv := LinearEquiv.ofInjective lift (eReal.symm.injective.comp hinj)
  let L := equiv.symm.toLinearMap
  refine ⟨LinearMap.range lift, L, equiv.symm.surjective, ?_, fun g =>
    (contDiff_comp_imaginaryParameter eReal (hH g) hD).continuous⟩
  intro v x g
  have hv : eReal v.val = pull (L v) := by
    have h := LinearEquiv.ofInjective_symm_apply lift (h := eReal.symm.injective.comp hinj) v
    change eReal.symm (pull (L v)) = v.val at h
    rw [← h, eReal.apply_symm_apply]
  have hparam : imaginaryParameter F Q' (eReal (x + v.val)) =
      imaginaryParameter F Q' (eReal x) + parameterRestrict eQ (imaginaryParameter F Q (L v)) := by
    rw [map_add, map_add, hv, parameterRestrict_imaginary eQ]
  have hx : imaginaryParameter F Q' (eReal x) ∈ D := hD ⟨eReal x, rfl⟩
  have hy : imaginaryParameter F Q' (eReal (x + v.val)) ∈ D := hD ⟨eReal (x + v.val), rfl⟩
  rw [hparam] at hy ⊢
  exact relativeEisensteinSeriesContinuation_add_parameterRestrict eQ q hQ hQ' ψ H D hH
    chart O hO hne hregular _ (hshift (L v)) _ hx hy g

end ImaginaryShift

namespace StandardParabolicFamily.StandardBruhatConstantTermData

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I J)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "Points" => AdelicGroupPoints F G
local notation "Fun" => Points → ℂ
local notation "Param" => ComplexCharacterParameter F (fam.P I)

/-- The Iwasawa height of the target intersection in the Bruhat piece. -/
theorem targetIwasawa (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (w : b.Index) : IsIwasawaCompact ((b.piece w).target.inclusion ≫ fam.p J) K :=
  ((b.piece w).iwasawa K hKmin).2

variable (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)

/-- Normalize the cell integral by removing the height twist at the parameter transported
by the Levi conjugation of the chosen Bruhat representative. -/
def normalizedIntertwiningValue (w : b.Index) (φ : Fun) (lam : Param) : Fun :=
  fun g => (b.targetIwasawa hKmin w).heightPower (-b.transportedParameter w lam) g *
    b.intertwiningValue hKmin w φ lam g

/-- Twisting the normalized value by the transported parameter recovers the cell integral. -/
theorem parameterTwist_normalizedIntertwiningValue (w : b.Index) (φ : Fun) (lam : Param) (g : Points) :
    (b.targetIwasawa hKmin w).parameterTwist (b.normalizedIntertwiningValue hKmin w φ lam)
      (b.transportedParameter w lam) g = b.intertwiningValue hKmin w φ lam g := by
  rw [IsIwasawaCompact.parameterTwist, normalizedIntertwiningValue, mul_right_comm,
    IsIwasawaCompact.heightPower_neg_mul_self, one_mul]

section Basis

variable (B : b.FullSourceIndex → Submodule ℂ (AdelicGroupPoints F G → ℂ))
  [∀ w, FiniteDimensional ℂ (B w)]

/-- One rational coset term of the relative series of a full-source cell's basis vector. -/
def relativeBasisTerm (w : b.FullSourceIndex) (j : Fin (Module.finrank ℂ (B w)))
    (lam : Param) (g : Points) : b.Cosets w.val → ℂ :=
  relativeEisensteinTerm (b.piece w.val).target.inclusion (fam.p J) (b.targetIwasawa hKmin w.val)
    (Module.finBasis ℂ (B w) j : Fun) (b.transportedParameter w.val lam) g

/-- The relative series of a full-source cell's basis vector at the Weyl parameter. -/
def relativeBasisSeries (w : b.FullSourceIndex) (j : Fin (Module.finrank ℂ (B w)))
    (lam : Param) (g : Points) : ℂ :=
  ∑' d, b.relativeBasisTerm hKmin B w j lam g d

variable [IsClosedImmersion (fam.p I).hom.hom.left]
  (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)

set_option maxHeartbeats 1400000 in
/-- In the common regular chamber, the constant term minus the full-source relative series
in fixed bases is the sum of the proper-source Bruhat pieces. The basis expansion takes
membership of the normalized values and summability of each basis series as inputs. -/
theorem eisensteinConstantTerm_sub_sum_relativeEisensteinBasis
    (hKI : IsIwasawaCompact (fam.p I) K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hKmax : IsMaximalCompactSubgroup F G K) (hrho : IsClosedSubgroup rho) (φ : Fun)
    (hφ : fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho I φ)
    (E : Param → Fun) (value : ∀ w : b.FullSourceIndex, Param → B w) (R : ℝ)
    (hE : ∀ lam, r.IsRegularParameter hA hT R lam → E lam = hKI.eisensteinSeries φ lam)
    (hvalue : ∀ lam, r.IsRegularParameter hA hT R lam →
      ∀ w : b.FullSourceIndex, (value w lam : Fun) = b.normalizedIntertwiningValue hKmin w.val φ lam)
    (hsum : ∀ lam, r.IsRegularParameter hA hT R lam →
      ∀ (w : b.FullSourceIndex) (j : Fin (Module.finrank ℂ (B w))) g,
        Summable (b.relativeBasisTerm hKmin B w j lam g)) :
    ∃ R₀ : ℝ, ∀ lam, r.IsRegularParameter hA hT R₀ lam → ∀ g,
      fam.constantTerm J (E lam) g -
        (∑ t : Σ w : b.FullSourceIndex, Fin (Module.finrank ℂ (B w)),
          (Module.finBasis ℂ (B t.1)).equivFun (value t.1 lam) t.2 *
            b.relativeBasisSeries hKmin B t.1 t.2 lam g) =
        ∑ w : {w : b.Index // b.sourceIndex w ≠ I}, b.summand hKmin w.val φ lam g := by
  classical
  obtain ⟨R₁, hct⟩ := fam.standardBruhatConstantTerm b hKI hKmin r hA hT rho hsmooth hKmax hrho φ hφ
  refine ⟨max R R₁, fun lam hlam g => ?_⟩
  have hR : r.IsRegularParameter hA hT R lam :=
    fun α hα => (le_max_left R R₁).trans_lt (hlam α hα)
  have hR₁ : r.IsRegularParameter hA hT R₁ lam :=
    fun α hα => (le_max_right R R₁).trans_lt (hlam α hα)
  have hfull (w : b.FullSourceIndex) : b.summand hKmin w.val φ lam g =
      ∑ j, (Module.finBasis ℂ (B w)).equivFun (value w lam) j * b.relativeBasisSeries hKmin B w j lam g := by
    have heq : b.summand hKmin w.val φ lam g =
        relativeEisensteinSeries (b.piece w.val).target.inclusion (fam.p J) (b.targetIwasawa hKmin w.val)
          (value w lam : Fun) (b.transportedParameter w.val lam) g := by
      unfold summand relativeEisensteinSeries relativeEisensteinTerm
      rw [hvalue lam hR w]
      simp only [parameterTwist_normalizedIntertwiningValue]
    exact heq.trans (relativeEisensteinSeries_eq_sum_finBasis (b.piece w.val).target.inclusion (fam.p J)
      (b.targetIwasawa hKmin w.val) (B w) (value w lam) (b.transportedParameter w.val lam) g
      (fun j => hsum lam hR w j g))
  have hsplit : (∑ w : b.FullSourceIndex, b.summand hKmin w.val φ lam g) +
      (∑ w : {w : b.Index // b.sourceIndex w ≠ I}, b.summand hKmin w.val φ lam g) =
        ∑ w : b.Index, b.summand hKmin w φ lam g := by
    rw [Subsingleton.elim b.instFintypeFullSourceIndex (Subtype.fintype (fun w => b.sourceIndex w = I))]
    exact Fintype.sum_subtype_add_sum_subtype (fun w => b.sourceIndex w = I)
      (fun w => b.summand hKmin w φ lam g)
  rw [hE lam hR, (hct lam hR₁).2.2, Finset.sum_apply, ← hsplit, Fintype.sum_sigma]
  simp_rw [hfull]
  abel

end Basis

variable (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)

/-- If the constant term, the coefficients and relative series, and the complementary sum
have a common holomorphy domain, the regular-chamber decomposition holds throughout that
domain. The meromorphy input for the complementary part is on the whole sum. -/
theorem eisensteinConstantTerm_sub_sum_eqOn_continuedRemainder
    {k : Type u} [Fintype k] (φ : Fun) (E : Param → Fun)
    (coef : k → Param → ℂ) (Φ : k → Param → Fun) (remainder : Param → Fun)
    (D : Set Param) (R : ℝ) {n : ℕ} (chart : (Fin n → ℂ) ≃ₗ[ℂ] Param)
    (hCT : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => fam.constantTerm J (E lam) g) D)
    (hcoef : ∀ t, IsMeromorphicInCoordinatesOn (coef t) D)
    (hΦ : ∀ t g, IsMeromorphicInCoordinatesOn (fun lam => Φ t lam g) D)
    (hrem : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => remainder lam g) D)
    (hregular : ∀ lam ∈ D, r.IsRegularParameter hA hT R lam → ∀ g,
      fam.constantTerm J (E lam) g - (∑ t, coef t lam * Φ t lam g) =
        ∑ w : {w : b.Index // b.sourceIndex w ≠ I}, b.summand hKmin w.val φ lam g)
    (hagree : ∀ lam ∈ D, r.IsRegularParameter hA hT R lam → ∀ g,
      remainder lam g = ∑ w : {w : b.Index // b.sourceIndex w ≠ I}, b.summand hKmin w.val φ lam g) :
    ∀ lam ∈ D, ∀ g,
      fam.constantTerm J (E lam) g - (∑ t, coef t lam * Φ t lam g) = remainder lam g := by
  intro lam hlam g
  have hbase := (hCT g).2 n chart
  have hsum := IsMeromorphicOn.sum (a := fun t z => coef t (chart z) * Φ t (chart z) g)
    Finset.univ hbase.1 hbase.2.1 (fun t _ => by
      simpa only [Set.inter_self, Pi.mul_def, Function.comp_apply] using
        ((hcoef t).2 n chart).mul ((hΦ t g).2 n chart))
  have hright := hsum.add ((hrem g).2 n chart)
  have heq := hbase.eqOn_of_eqOn_open hright
    (r.isOpen_regularParameter_inCoordinates hA hT R chart)
    (r.nonempty_regularParameter_inCoordinates hA hT R chart) (fun z hz => by
      have hzD : chart z ∈ D := hz.2.1
      have hzR : r.IsRegularParameter hA hT R (chart z) := hz.1
      simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply]
      exact sub_eq_iff_eq_add'.mp ((hregular _ hzD hzR g).trans (hagree _ hzD hzR g).symm))
  have hmem : chart.symm lam ∈ chart ⁻¹' D ∩ (chart ⁻¹' D ∩ chart ⁻¹' D) := by
    have h : chart.symm lam ∈ chart ⁻¹' D := by simpa using hlam
    exact ⟨h, h, h⟩
  apply sub_eq_iff_eq_add'.mpr
  simpa only [Function.comp_apply, Pi.add_apply, Finset.sum_apply, LinearEquiv.apply_symm_apply]
    using heq hmem

end StandardParabolicFamily.StandardBruhatConstantTermData

end Langlands.Global
