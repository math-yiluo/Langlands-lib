import Langlands.BaseChange.Unitary.SimilitudeClosedStandardLevi
import Langlands.BaseChange.Unitary.SimilitudeSatake
import Langlands.BaseChange.LeviNormDescent
import Langlands.Group.GL.UpperTriangularCartan
import Langlands.Group.GL.UpperBruhatCells
import Langlands.Group.RelativeWeyl
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.Filtration.ObjectDefinitions
import Langlands.Representation.Induction.ClosedSemidirect
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Unramified principal series of unitary similitude groups -/

noncomputable section

open CategoryTheory MeasureTheory Topology
open scoped NNReal Pointwise

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl
open Langlands.ClosedSemidirect
open Langlands.Shimura (CompactOpenLevel)

universe u

namespace PrincipalSeries

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The subgroups used to form normalized induction, Jacquet modules and fixed vectors. -/
structure BorelData (G : Type u) [Group G] [TopologicalSpace G] where
  borel : Triple G
  level : CompactOpenLevel G
  opposite : Subgroup G
  closed_opposite : IsClosed (opposite : Set G)

namespace BorelData

variable (B : BorelData G)

abbrev W := Weyl B.borel.M

/-- The trivial character on the actual unipotent radical. -/
def trivialRadical : Character B.borel where
  theta := 1
  locallyConstant := by
    change IsLocallyConstant (fun _ : B.borel.U => (1 : ℂ))
    exact IsLocallyConstant.const _
  invariant := Jacquet.Localization.isInvariant_one B.borel.U B.borel.M B.borel.normalizes

/-- Intersection of a compact open level with a closed subgroup. -/
def restrictLevel (K : CompactOpenLevel G) (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    CompactOpenLevel H where
  openSubgroup := K.openSubgroup.comap H.subtype continuous_subtype_val
  isCompact := (show IsClosedEmbedding (Subtype.val : H → G) from
    ⟨IsEmbedding.subtypeVal, by simpa using hH⟩).isCompact_preimage K.isCompact

/-- The torus level is the intersection with the ambient compact open group. -/
def torusLevel : CompactOpenLevel B.borel.M :=
  restrictLevel B.level B.borel.M B.borel.closed_M

/-- Intersect the Borel data with a closed subgroup containing the torus. -/
def restrict (H : Subgroup G) (hH : IsClosed (H : Set G)) (hM : B.borel.M ≤ H) :
    BorelData H where
  borel :=
    { M := B.borel.M.comap H.subtype
      U := B.borel.U.comap H.subtype
      P := B.borel.P.comap H.subtype
      closed_M := B.borel.closed_M.preimage continuous_subtype_val
      closed_U := B.borel.closed_U.preimage continuous_subtype_val
      closed_P := B.borel.closed_P.preimage continuous_subtype_val
      normalizes := by
        intro m hm
        exact Subgroup.mem_normalizer_iff.mpr fun x =>
          Subgroup.mem_normalizer_iff.mp (B.borel.normalizes hm) (x : G)
      intersection := by
        apply le_antisymm _ bot_le
        intro x hx
        have h : (x : G) ∈ B.borel.M ⊓ B.borel.U := hx
        rw [B.borel.intersection, Subgroup.mem_bot] at h
        exact Subgroup.mem_bot.mpr (Subtype.ext h)
      product_eq := by
        ext x
        change (x : G) ∈ B.borel.P ↔ _
        rw [show ((x : G) ∈ B.borel.P) ↔ (x : G) ∈ (B.borel.P : Set G) from Iff.rfl,
          B.borel.product_eq]
        constructor
        · rintro ⟨m, hm, v, hv, he⟩
          have hmH := hM hm
          have hvH : v ∈ H := by
            change m * v = (x : G) at he
            rw [← inv_mul_cancel_left m v, he]
            exact H.mul_mem (H.inv_mem hmH) x.property
          exact ⟨⟨m, hmH⟩, hm, ⟨v, hvH⟩, hv, Subtype.ext he⟩
        · rintro ⟨m, hm, v, hv, he⟩
          exact ⟨m, hm, v, hv, congrArg Subtype.val he⟩ }
  level := restrictLevel B.level H hH
  opposite := B.opposite.comap H.subtype
  closed_opposite := B.closed_opposite.preimage continuous_subtype_val

/-- A character of the actual torus that is trivial at its compact open level. -/
structure UnramifiedCharacter where
  toMonoidHom : B.borel.M →* ℂˣ
  trivial_on_level : B.torusLevel.subgroup ≤ toMonoidHom.ker

namespace UnramifiedCharacter

variable {B} (χ : B.UnramifiedCharacter)

/-- Unramifiedness implies smoothness. -/
def smoothCharacter [IsTopologicalGroup G] : Langlands.Induction.SmoothCharacter ℂ B.borel.M where
  toMonoidHom := χ.toMonoidHom
  isOpen_ker := Subgroup.isOpen_mono χ.trivial_on_level B.torusLevel.openSubgroup.isOpen

/-- The absolute value of a unitary character is identically one. -/
def IsUnitary : Prop := ∀ t, ‖(χ.toMonoidHom t : ℂ)‖ = 1

/-- The left Weyl action on characters is induced by inverse conjugation. -/
def weylCharacter (w : B.W) : B.borel.M →* ℂˣ :=
  χ.toMonoidHom.comp (torusAction B.borel.M w⁻¹).toMonoidHom

/-- Stabilizer of the inducing character on the full torus. -/
def stabilizer : Set B.W := {w | χ.weylCharacter w = χ.toMonoidHom}

/-- Stabilizer of the absolute value on the full torus. -/
def absoluteStabilizer : Set B.W :=
  {w | ∀ t, ‖(χ.weylCharacter w t : ℂ)‖ = ‖(χ.toMonoidHom t : ℂ)‖}

theorem stabilizer_subset_absoluteStabilizer : χ.stabilizer ⊆ χ.absoluteStabilizer := by
  intro w hw t
  change χ.weylCharacter w = χ.toMonoidHom at hw
  rw [hw]

end UnramifiedCharacter

/-- A torus-normalizer representative contained in the hyperspecial group. -/
structure WeylRepresentative where
  element : normalizer B.borel.M
  mem_level : (element : G) ∈ B.level.subgroup

namespace WeylRepresentative

variable {B} (n : B.WeylRepresentative)

/-- The class in the actual relative Weyl group. -/
def classOf : B.W := QuotientGroup.mk n.element

/-- Conjugating by a hyperspecial representative preserves unramifiedness. -/
def translate (χ : B.UnramifiedCharacter) : B.UnramifiedCharacter where
  toMonoidHom := χ.weylCharacter n.classOf
  trivial_on_level := by
    intro t ht
    apply χ.trivial_on_level
    change ((torusAction B.borel.M n.classOf⁻¹ t : B.borel.M) : G) ∈ B.level.subgroup
    change (t : G) ∈ B.level.subgroup at ht
    rw [classOf, ← QuotientGroup.mk_inv, torusAction_mk_apply]
    exact B.level.subgroup.mul_mem
      (B.level.subgroup.mul_mem (B.level.subgroup.inv_mem n.mem_level) ht)
      (by simpa using n.mem_level)

end WeylRepresentative

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- Actual positive-half-modulus normalized smooth induction from the Borel. -/
abbrev principalSeries (χ : B.UnramifiedCharacter) : SmoothRep.{0, u, u} ℂ G :=
  B.trivialRadical.normalizedInductionFunctor.obj χ.smoothCharacter.toSmoothRep

/-- Evaluation in the right-translation realization of principal series. -/
abbrev eval (χ : B.UnramifiedCharacter) (f : B.principalSeries χ) (g : G) : ℂ :=
  B.trivialRadical.eval B.borel.halfModulus χ.smoothCharacter.toSmoothRep.representation f g

/-- The actual, unnormalized, unipotent coinvariants restricted to the torus. -/
abbrev jacquet (V : SmoothRep.{0, u, u} ℂ G) : Rep.{u} ℂ B.borel.M :=
  Rep.of (Jacquet.Localization.action V.representation B.borel.U
    B.trivialRadical.theta B.borel.M B.borel.normalizes B.trivialRadical.invariant)

/-- The Weyl-labelled one-dimensional factors of an unnormalized Jacquet module. -/
def HasWeylWeights (χ : B.UnramifiedCharacter) (V : SmoothRep.{0, u, u} ℂ G)
    (labels : Set B.W) : Prop :=
  ∃ (m : ℕ) (e : Fin m ≃ labels) (s : ObjectRepFiltration (B.jacquet V) m),
    ∀ i, Nonempty ((s.gradedRepresentation i).ρ.Equiv
      (Langlands.characterRepresentation (B.borel.halfModulus * χ.weylCharacter (e i).val)))

/-- Irreducible spherical subquotient of normalized principal series. -/
def IsSphericalConstituent (χ : B.UnramifiedCharacter) (V : SmoothRep.{0, u, u} ℂ G) : Prop :=
  V.IsIrreducible ∧ V.IsSubquotient (B.principalSeries χ) ∧
    Module.finrank ℂ (fixedVectors V.representation B.level.subgroup) = 1

end BorelData

/-- Valuation coordinates and the uniformizer section on an unramified torus. -/
structure TorusCoordinates (B : BorelData G) where
  rank : ℕ
  q : ℕ
  one_lt_q : 1 < q
  valuation : B.borel.M →* Multiplicative (Fin rank → ℤ)
  uniformizer : Multiplicative (Fin rank → ℤ) →* B.borel.M
  valuation_uniformizer : ∀ τ, valuation (uniformizer τ) = τ
  ker_valuation : valuation.ker = B.torusLevel.subgroup

namespace TorusCoordinates

variable {B : BorelData G} (T : TorusCoordinates B)

abbrev Lattice := Fin T.rank → ℤ

/-- Evaluation of a cocharacter at the uniformizer. -/
def atUniformizer (τ : T.Lattice) : B.borel.M := T.uniformizer (Multiplicative.ofAdd τ)

/-- The real absolute-value parameter with positive exponent, paired with a cocharacter.
Labesse's parameter is its negative. -/
def mu (χ : B.UnramifiedCharacter) (τ : T.Lattice) : ℝ :=
  Real.log ‖(χ.toMonoidHom (T.atUniformizer τ) : ℂ)‖ / Real.log (T.q : ℝ)

theorem norm_atUniformizer (χ : B.UnramifiedCharacter) (τ : T.Lattice) :
    ‖(χ.toMonoidHom (T.atUniformizer τ) : ℂ)‖ = (T.q : ℝ) ^ T.mu χ τ := by
  have hq : (1 : ℝ) < T.q := by exact_mod_cast T.one_lt_q
  have hχ : 0 < ‖(χ.toMonoidHom (T.atUniformizer τ) : ℂ)‖ :=
    norm_pos_iff.mpr (Units.ne_zero _)
  rw [mu, Real.rpow_def_of_pos (lt_trans zero_lt_one hq),
    mul_comm (Real.log (T.q : ℝ)), div_mul_cancel₀ _ (Real.log_pos hq).ne', Real.exp_log hχ]

end TorusCoordinates

/-- The two types of unramified rank-one root groups, with the residue degree of the
rank-one field measured relative to the residue cardinality `q`. For a product of
local fields the degree includes that of its local factor over the base field. -/
inductive RankOneKind
  | reduced (residueDegree : ℕ)
  | multipliable (residueDegree : ℕ)
  deriving DecidableEq

namespace RankOneKind

def residueDegree : RankOneKind → ℕ
  | .reduced f | .multipliable f => f

/-- The residue-degree-weighted coefficient in `2ρ`. In a multipliable direction
the doubled root contributes `f` and its half contributes `2f`. -/
def weightedMultiplicity : RankOneKind → ℕ
  | .reduced f => f
  | .multipliable f => 2 * f

def qRoot (q : ℕ) (kind : RankOneKind) : ℕ := q ^ kind.residueDegree

def qHalf (q : ℕ) : RankOneKind → ℕ
  | .reduced _ => 1
  | .multipliable f => q ^ (2 * f)

end RankOneKind

/-- A positive system on the unramified torus. Indices run over the positive
nonmultipliable roots, one per positive ray. Coroots are the translations from
the simply connected rank-one groups. -/
structure RootData {B : BorelData G} (T : TorusCoordinates B) where
  count : ℕ
  root : Fin count → T.Lattice →+ ℤ
  root_injective : Function.Injective root
  coroot : Fin count → T.Lattice
  reflection : Fin count → B.W
  coroot_pairing : ∀ i, root i (coroot i) = 2
  kind : Fin count → RankOneKind
  positive_degree : ∀ i, 0 < (kind i).residueDegree
  simple : Finset (Fin count)
  simple_iff : ∀ i, i ∈ simple ↔ ¬ ∃ j k, root i = root j + root k
  action : B.W →* MulAut (Multiplicative T.Lattice)
  valuation_equivariant : ∀ w t,
    T.valuation (torusAction B.borel.M w t) = action w (T.valuation t)
  reflection_action : ∀ i τ,
    (action (reflection i) (Multiplicative.ofAdd τ)).toAdd =
      τ - root i τ • coroot i
  root_action : ∀ w i, ∃ j, (∀ τ,
    root i ((action w (Multiplicative.ofAdd τ)).toAdd) = root j τ) ∨ (∀ τ,
    root i ((action w (Multiplicative.ofAdd τ)).toAdd) = -root j τ)

namespace RootData

variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

/-- The weakly negative chamber for Labesse's parameter `-T.mu χ`. -/
def IsAntidominant (χ : B.UnramifiedCharacter) : Prop :=
  ∀ i ∈ R.simple, 0 ≤ T.mu χ (R.coroot i)

/-- The weakly positive chamber for Labesse's parameter `-T.mu χ`. -/
def IsDominant (χ : B.UnramifiedCharacter) : Prop :=
  ∀ i ∈ R.simple, T.mu χ (R.coroot i) ≤ 0

/-- Strict positivity for Labesse's parameter `-T.mu χ`, with zero pairings exactly
on the simple directions of the standard Levi. -/
def IsStrictlyParabolicPositive (J : Finset (Fin R.count)) (χ : B.UnramifiedCharacter) :
    Prop :=
  J ⊆ R.simple ∧
    ∀ i ∈ R.simple, (i ∈ J → T.mu χ (R.coroot i) = 0) ∧
      (i ∉ J → T.mu χ (R.coroot i) < 0)

/-- A torus valuation strictly positive on all positive roots. -/
def IsRegularPositive (τ : T.Lattice) : Prop := ∀ i, 0 < R.root i τ

/-- The half-sum of positive roots with multiplicities, evaluated at `τ`. -/
def rho (τ : T.Lattice) : ℝ :=
  (∑ i, ((R.kind i).weightedMultiplicity : ℝ) * (R.root i τ : ℝ)) / 2

/-- The rank-one parameter of the inducing character. -/
def z (χ : B.UnramifiedCharacter) (i : Fin R.count) : ℂ :=
  χ.toMonoidHom (T.atUniformizer (R.coroot i))

/-- The positive directions sent to negative directions by a Weyl element. -/
def inversions (w : B.W) : Finset (Fin R.count) := by
  classical
  exact Finset.univ.filter fun i => ∃ j, ∀ τ,
    R.root i ((R.action w⁻¹ (Multiplicative.ofAdd τ)).toAdd) = -R.root j τ

def InConvergenceCone (χ : B.UnramifiedCharacter) (w : B.W) : Prop :=
  ∀ i ∈ R.inversions w, ‖R.z χ i‖ < 1

/-- Casselman's factor. In the reduced case the common factor `1 + z` is cancelled. -/
def rankOneC (i : Fin R.count) (z : ℂ) : ℂ :=
  let qβ : ℂ := ((R.kind i).qRoot T.q : ℂ)
  match R.kind i with
  | .reduced _ => (1 - qβ⁻¹ * z) / (1 - z)
  | .multipliable _ =>
    let b : ℂ := ((Real.sqrt ((R.kind i).qHalf T.q : ℝ))⁻¹ : ℝ)
    ((1 - qβ⁻¹ * b * z) * (1 + b * z)) / (1 - z ^ 2)

/-- The product over the positive inversion directions. -/
def c (χ : B.UnramifiedCharacter) (w : B.W) : ℂ :=
  ∏ i ∈ R.inversions w, R.rankOneC i (R.z χ i)

end RootData

namespace BorelData

variable (B : BorelData G) [IsTopologicalGroup G]

/-- The radical of the standard intertwining integral for a representative `n`. -/
def intertwiningRadical (n : B.WeylRepresentative) : Subgroup G :=
  B.borel.U ⊓ B.opposite.comap (MulAut.conj (n.element : G)⁻¹).toMonoidHom

theorem isClosed_intertwiningRadical (n : B.WeylRepresentative) :
    IsClosed (B.intertwiningRadical n : Set G) :=
  B.borel.closed_U.inter (B.closed_opposite.preimage (by
    change Continuous fun g : G => (n.element : G)⁻¹ * g * ((n.element : G)⁻¹)⁻¹
    fun_prop))

/-- Haar measure giving the compact open subgroup volume one. -/
def compactOpenHaar (K : CompactOpenLevel G) [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : Measure G :=
  Measure.haarMeasure
    { carrier := K.subgroup
      isCompact' := K.isCompact
      interior_nonempty' := by
        change (interior (K.openSubgroup : Set G)).Nonempty
        rw [K.openSubgroup.isOpen.interior_eq]
        exact ⟨1, K.subgroup.one_mem⟩ }

variable [LocallyCompactSpace G]

/-- Haar measure giving the distinguished level volume one. -/
def levelHaar [MeasurableSpace G] [BorelSpace G] : Measure G := compactOpenHaar B.level

/-- Casselman's spherical vector is normalized by its value at the identity. -/
def IsStandardSphericalVector (χ : B.UnramifiedCharacter) (f : B.principalSeries χ) : Prop :=
  f ∈ fixedVectors (B.principalSeries χ).representation B.level.subgroup ∧ B.eval χ f 1 = 1

/-- The actual Weyl-labelled Jacquet filtration of the full principal series. -/
def JacquetStatement : Prop :=
  ∀ χ, B.HasWeylWeights χ (B.principalSeries χ) Set.univ

/-- Equality of the actual spherical intertwining integral with the rank-one product. -/
def SphericalCFunctionStatement {T : TorusCoordinates B} (R : RootData T) : Prop :=
  Function.Surjective (WeylRepresentative.classOf (B := B)) ∧
  ∀ (χ : B.UnramifiedCharacter) (n : B.WeylRepresentative),
    R.InConvergenceCone χ n.classOf →
    ∃ (f : B.principalSeries χ) (f' : B.principalSeries (n.translate χ)),
      B.IsStandardSphericalVector χ f ∧ B.IsStandardSphericalVector (n.translate χ) f' ∧
      let U := B.intertwiningRadical n
      letI : MeasurableSpace U := _root_.borel U
      letI : BorelSpace U := ⟨rfl⟩
      haveI : LocallyCompactSpace U :=
        (show IsClosedEmbedding (Subtype.val : U → G) from
          ⟨IsEmbedding.subtypeVal, by simpa [U] using
            B.isClosed_intertwiningRadical n⟩).locallyCompactSpace
      let K := restrictLevel B.level U (B.isClosed_intertwiningRadical n)
      let du := compactOpenHaar K
      ∀ g : G,
        let integrand := fun x : U => B.eval χ f ((n.element : G)⁻¹ * x * g)
        Integrable integrand du ∧
          (∫ x, integrand x ∂du) = R.c χ n.classOf * B.eval (n.translate χ) f' g

/-- The one-dimensional hyperspecial line and the unique spherical constituent.
It is a subrepresentation in Labesse's negative chamber and a quotient in his positive chamber. -/
def SphericalSubrepresentationStatement {T : TorusCoordinates B} (R : RootData T) : Prop :=
  ∀ χ : B.UnramifiedCharacter,
    Module.finrank ℂ (fixedVectors (B.principalSeries χ).representation B.level.subgroup) = 1 ∧
    ∃ V : SmoothRep.{0, u, u} ℂ G,
      B.IsSphericalConstituent χ V ∧
      (∀ V', B.IsSphericalConstituent χ V' → Nonempty (V' ≅ V)) ∧
      (R.IsAntidominant χ → V.IsSubrepresentation (B.principalSeries χ)) ∧
      (R.IsDominant χ → V.IsQuotient (B.principalSeries χ))

end BorelData

end PrincipalSeries

namespace SimilitudeModel

open GeneralLinear (BlockShape)

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The lower unipotent radical in the same antidiagonal matrix coordinates. -/
def oppositeRadical : Subgroup C.G :=
  (GeneralLinear.lowerUnipotent n C.M).comap C.linearMatrix

theorem isClosed_oppositeRadical : IsClosed (C.oppositeRadical : Set C.G) :=
  GeneralLinear.UpperUnipotent.isClosed.preimage (by
    change Continuous fun g : C.G =>
      GeneralLinear.weylLong n C.M * C.linearMatrix g * (GeneralLinear.weylLong n C.M)⁻¹
    fun_prop)

private theorem conj_mem_radical (t : C.T) {v : C.G} (hv : v ∈ C.N) :
    t.val * v * t.val⁻¹ ∈ C.N := by
  let P := BlockShape.singletons n
  obtain ⟨m, hm⟩ : C.linearMatrix t.val ∈ P.leviSubgroup C.M := t.property
  change C.linearMatrix v ∈ GeneralLinear.upperUnipotent n C.M at hv
  change C.linearMatrix (t.val * v * t.val⁻¹) ∈ GeneralLinear.upperUnipotent n C.M
  rw [← BlockShape.singletons_unipotentSubgroup (n := n) C.M, map_mul, map_mul, map_inv, ← hm]
  apply P.levi_conj_mem_unipotentSubgroup C.M m
  change C.linearMatrix v ∈ (BlockShape.singletons n).unipotentSubgroup C.M
  rwa [BlockShape.singletons_unipotentSubgroup]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- The principal-series Borel, hyperspecial level and opposite radical on the
actual similitude group. -/
def principalSeriesBorel : PrincipalSeries.BorelData C.G where
  borel :=
    { M := C.T
      U := C.N
      P := C.B
      closed_M := ((BlockShape.singletons n).isClosed_leviSubgroup C.M).preimage
        C.continuous_linearMatrix
      closed_U := GeneralLinear.UpperUnipotent.isClosed.preimage C.continuous_linearMatrix
      closed_P := (GeneralLinear.isClosed_upperTriangularSubgroup n C.M).preimage
        C.continuous_linearMatrix
      normalizes := by
        intro t ht
        apply Subgroup.mem_normalizer_iff.mpr
        intro v
        refine ⟨C.conj_mem_radical ⟨t, ht⟩, fun hv => ?_⟩
        simpa [mul_assoc] using C.conj_mem_radical ⟨t⁻¹, C.T.inv_mem ht⟩ hv
      intersection := by
        apply le_antisymm _ bot_le
        intro g hg
        have ht := (C.mem_T_iff g).mp hg.1
        have hu : C.linearMatrix g ∈ GeneralLinear.upperUnipotent n C.M := hg.2
        apply Subgroup.mem_bot.mpr
        apply C.linearMatrix_injective
        rw [map_one]
        apply Units.ext
        apply Matrix.ext
        intro i j
        by_cases hij : i = j
        · subst j
          simpa only [Units.val_one, Matrix.one_apply_eq] using hu.2 i
        · simpa only [Units.val_one, Matrix.one_apply_ne hij] using ht hij
      product_eq := by
        ext g
        exact (C.mem_B_iff g).trans ⟨
          fun ⟨t, v, h⟩ => ⟨t, t.property, v, v.property, h⟩,
          fun ⟨t, ht, v, hv, h⟩ => ⟨⟨t, ht⟩, ⟨v, hv⟩, h⟩⟩ }
  level := C.K
  opposite := C.oppositeRadical
  closed_opposite := C.isClosed_oppositeRadical

/-- The unramified characters in the Satake and induction models coincide. -/
def satakeCharacterEquiv :
    C.UnramifiedCharacter ≃ C.principalSeriesBorel.UnramifiedCharacter where
  toFun χ := ⟨χ.val, fun _ ht => χ.property _ ht⟩
  invFun χ := ⟨χ.toMonoidHom, fun _ ht => χ.trivial_on_level ht⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem mulEquivHaarChar_borel {M : Type*} [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] [LocallyCompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (a : M ≃ₜ* M) :
    (letI : MeasurableSpace M := _root_.borel M
     letI : BorelSpace M := ⟨rfl⟩
     mulEquivHaarChar a) = mulEquivHaarChar a := by
  borelize M
  rfl

theorem principalSeriesBorel_modulus (t : C.T) :
    ((C.principalSeriesBorel.borel.modulus t : ℝ≥0ˣ) : ℝ≥0) = C.borelModulus t := by
  let : MeasurableSpace C.G := C.borelMeasurableSpace
  let : BorelSpace C.G := C.borelSpace
  let : LocallyCompactSpace C.N := C.principalSeriesBorel.borel.closed_U.locallyCompactSpace
  let α := HaarModulus.normalizerConj C.N ⟨t.val, C.principalSeriesBorel.borel.normalizes t.property⟩
  have he : α = C.torusConj t := ContinuousMulEquiv.ext fun _ => Subtype.ext rfl
  change (letI : MeasurableSpace C.N := _root_.borel C.N
          letI : BorelSpace C.N := ⟨rfl⟩
          mulEquivHaarChar α) = mulEquivHaarChar (C.torusConj t)
  rw [he]
  exact mulEquivHaarChar_borel _

omit [IsTopologicalRing S] [T2Space S] [NeZero n] in
theorem torus_le_standardLevi (P : StandardLeviShape C.unitary) : C.T ≤ C.standardLevi P := by
  intro g hg
  have hdiag := (C.mem_T_iff g).mp hg
  rw [C.mem_standardLevi_iff]
  intro w
  apply (mem_leviSubgroup_iff_offBlock_eq_zero _ _).mpr
  intro i j a b hij
  have hne : (P.blocks w).index i a ≠ (P.blocks w).index j b := by
    intro h
    exact hij (congrArg Sigma.fst ((P.blocks w).indexEquiv.injective h))
  exact congrFun (hdiag hne) w

instance (P : StandardLeviShape C.unitary) : LocallyCompactSpace (C.standardLevi P) :=
  (show IsClosedEmbedding (Subtype.val : C.standardLevi P → C.G) from
    ⟨IsEmbedding.subtypeVal, by simpa using C.isClosed_standardLevi P⟩).locallyCompactSpace

/-- The standard Levi's Borel and hyperspecial level are intersections inside the
same ambient similitude group. -/
def standardLeviPrincipalSeriesBorel (P : StandardLeviShape C.unitary) :
    PrincipalSeries.BorelData (C.standardLevi P) :=
  C.principalSeriesBorel.restrict _ (C.isClosed_standardLevi P) (C.torus_le_standardLevi P)

/-- The torus of the Levi, included into the ambient diagonal torus. -/
def standardLeviTorusInclusion (P : StandardLeviShape C.unitary) :
    (C.standardLeviPrincipalSeriesBorel P).borel.M →* C.T where
  toFun t := ⟨t.val.val, t.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Diagonal valuations in the published matrix chart. -/
def diagonalOrd (t : C.T) (w : C.unitary.W) (i : Fin n) : ℤ :=
  -WithZero.log ((C.unitary.localData w).discreteValuation (C.linearMatrix t.val i i w))

/-- The positive relative weight attached to an allowed upper matrix entry. -/
def entryWeight {G : Type*} [Group G] [TopologicalSpace G]
    {B : PrincipalSeries.BorelData G} (T : PrincipalSeries.TorusCoordinates B)
    (inclusion : B.borel.M →* C.T) (e : C.unitary.W × Fin n × Fin n)
    (τ : T.Lattice) : ℤ :=
  let t := inclusion (T.atUniformizer τ)
  C.diagonalOrd t e.1 e.2.1 - C.diagonalOrd t e.1 e.2.2

/-- An upper entry of the full Borel or of its intersection with a standard Levi. -/
def IsPositiveEntry (P : Option (StandardLeviShape C.unitary))
    (e : C.unitary.W × Fin n × Fin n) : Prop :=
  e.2.1 < e.2.2 ∧
    ∀ shape ∈ P, (shape.blocks e.1).coordinateBlock e.2.1 =
      (shape.blocks e.1).coordinateBlock e.2.2

/-- Positive roots and rank-one degrees checked against the actual diagonal
weights and the residue fields of the matrix factors. Each index is maximal
among the positive entry weights on its ray. The weighted count uses both entries
of a conjugate pair and counts a fixed entry with half its coefficient-field degree. -/
def HasMatrixRootData {G : Type*} [Group G] [TopologicalSpace G]
    {B : PrincipalSeries.BorelData G} (T : PrincipalSeries.TorusCoordinates B)
    (R : PrincipalSeries.RootData T) (inclusion : B.borel.M →* C.T)
    (P : Option (StandardLeviShape C.unitary)) : Prop := by
  classical
  letI : Fintype C.unitary.W := Fintype.ofFinite _
  let entries := Finset.univ.filter (C.IsPositiveEntry P)
  let weight := C.entryWeight T inclusion
  exact ∃ degree : C.unitary.W → ℕ,
    (∀ w, (C.unitary.localData w).residueCardinality = T.q ^ degree w) ∧
    (∀ e ∈ entries, ∃ i, (⇑(R.root i) = weight e) ∨
      (∃ f, R.kind i = .multipliable f ∧ ∀ τ, R.root i τ = 2 * weight e τ)) ∧
    (∀ i, ∀ e ∈ entries, ¬ ∀ τ, weight e τ = 2 * R.root i τ) ∧
    (∀ i,
      (∑ e ∈ entries.filter (fun e => ⇑(R.root i) = weight e), degree e.1) =
        2 * (R.kind i).residueDegree ∧
      (∑ e ∈ entries.filter (fun e => ∀ τ, R.root i τ = 2 * weight e τ), degree e.1) =
        match R.kind i with
        | .reduced _ => 0
        | .multipliable f => 4 * f)

/-- A statement on valuation and root coordinates of a fixed matrix Borel.
The first conjunct gives existence of such coordinates. -/
def ForMatrixRootData {G : Type*} [Group G] [TopologicalSpace G]
    (B : PrincipalSeries.BorelData G) (inclusion : B.borel.M →* C.T)
    (P : Option (StandardLeviShape C.unitary)) (q : ℕ)
    (statement : (T : PrincipalSeries.TorusCoordinates B) → PrincipalSeries.RootData T → Prop) :
    Prop :=
  (∃ T R, T.q = q ∧ C.HasMatrixRootData T R inclusion P) ∧
    ∀ T R, T.q = q → C.HasMatrixRootData T R inclusion P → statement T R

/-- The spherical intertwining formula in the group and in every standard Levi. -/
def SphericalCFunction (q : ℕ) : Prop :=
  C.ForMatrixRootData C.principalSeriesBorel (MonoidHom.id C.T) none q
    (fun _ R => C.principalSeriesBorel.SphericalCFunctionStatement R) ∧
  ∀ P, C.ForMatrixRootData (C.standardLeviPrincipalSeriesBorel P)
    (C.standardLeviTorusInclusion P) (some P) q
    (fun _ R => (C.standardLeviPrincipalSeriesBorel P).SphericalCFunctionStatement R)

/-- The fixed line and spherical constituent in the group and every standard Levi. -/
def SphericalSubrepresentation (q : ℕ) : Prop :=
  C.ForMatrixRootData C.principalSeriesBorel (MonoidHom.id C.T) none q
    (fun _ R => C.principalSeriesBorel.SphericalSubrepresentationStatement R) ∧
  ∀ P, C.ForMatrixRootData (C.standardLeviPrincipalSeriesBorel P)
    (C.standardLeviTorusInclusion P) (some P) q
    (fun _ R => (C.standardLeviPrincipalSeriesBorel P).SphericalSubrepresentationStatement R)

end SimilitudeModel

section LocalField

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (D : UnramifiedSimilitudeDatum F n)

/-- S5. The Weyl-labelled unnormalized Jacquet weights of the full normalized
principal series, over the base, its unramified scalar extension and their Levis. -/
def UnramifiedSimilitudePrincipalSeriesJacquet : Prop :=
  D.base.principalSeriesBorel.JacquetStatement ∧
  D.upper.principalSeriesBorel.JacquetStatement ∧
  (∀ P, (D.base.standardLeviPrincipalSeriesBorel P).JacquetStatement) ∧
  (∀ P, (D.upper.standardLeviPrincipalSeriesBorel P).JacquetStatement)

/-- S5. Casselman's spherical intertwining formula for the base and upper groups
and their standard Levis, with the multipliable factors in the product. -/
def UnramifiedSimilitudeSphericalCFunction : Prop :=
  let q := (LocalFieldData.ofInstances F).residueCardinality
  D.base.SphericalCFunction q ∧ D.upper.SphericalCFunction q

/-- S5. The hyperspecial fixed line and the two chamber descriptions of the
spherical constituent over the base and extension and for every standard Levi. -/
def UnramifiedSimilitudeSphericalSubrepresentation : Prop :=
  let q := (LocalFieldData.ofInstances F).residueCardinality
  D.base.SphericalSubrepresentation q ∧ D.upper.SphericalSubrepresentation q

end LocalField

end Langlands.BaseChange.Unitary
