import Langlands.Shimura.Unitary.HarrisClozelSplitStableMatching
import Langlands.Shimura.Unitary.HarrisClozelRationalPlaceProduct
import Langlands.Shimura.Unitary.HarrisClozelSplitUnitaryTopology
import Langlands.HarmonicAnalysis.UnitConjugation.SeparableOrbitalPoint
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.HarmonicAnalysis.Bicharacter.SelfDual
import Langlands.Global.AdelicSpaceLevelTopologyProof
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.AdelicLocalCharacterNorm

/-! # Stable matching at a place of `E` split in `F`

At a place `v` of the totally real field `E` split in the CM field `F` as `w` and `w' = c(w)`, the
group `(E_v ⊗_E A)ˣ` is `G(F_w) × G(F_{w'})`, the twist `x ↦ σ_v(x)⁻¹` becomes the exchange twist
of the local component `G(F_{w'}) ≃ G(F_w)` of the involution, and the unitary group `U(E_v)` is
`G(F_w)`. Transporting `isStableFibreMatching_exchange` along these identifications gives
`IsPlaceFactorStableMatching` at `v` for `φ ⊗ ψ` and the convolution `φ * (ψ ∘ c⁻¹)`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory Topology MeasureTheory MeasureTheory.Measure NumberField Polynomial
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.GroupScheme
open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.Shimura.KottwitzLocal
open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation
open scoped TensorProduct CategoryTheory.MonObj NNReal ENNReal

namespace Langlands.Shimura.HarrisClozel

open scoped PlaceFactor

section Pair

/-- A product over a two-element index set is the product of its two factors, as topological
groups. -/
def pairContinuousEquiv {I : Type*} {G : I → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (i j : I) (hij : i ≠ j) (hcover : ∀ k, k = i ∨ k = j) :
    (∀ k, G k) ≃ₜ* G i × G j := by
  classical
  let e := pairEvaluation (G := G) i j hij hcover
  refine
    { toMulEquiv := e
      continuous_toFun := (continuous_apply i).prodMk (continuous_apply j)
      continuous_invFun := ?_ }
  have hs : (fun x : G i × G j => e.symm x) =
      fun x => Pi.mulSingle i x.1 * Pi.mulSingle j x.2 := by
    funext x
    apply e.injective
    rw [e.apply_symm_apply]
    change x = (Pi.mulSingle i x.1 i * Pi.mulSingle j x.2 i,
      Pi.mulSingle i x.1 j * Pi.mulSingle j x.2 j)
    simp [hij, hij.symm]
  change Continuous fun x => e.symm x
  rw [hs]
  exact ((continuous_mulSingle i).comp continuous_fst).mul
    ((continuous_mulSingle j).comp continuous_snd)

/-- Let `s : B ≃* G₁ × G₂`. If the elements of `B` commuting with `P` commute with each other,
then the elements of `G₁` commuting with the first coordinate of `s P` commute with each other. -/
theorem commute_fst_of_commute {B G₁ G₂ S : Type*} [Group B] [Group G₁] [Group G₂]
    [EquivLike S B (G₁ × G₂)] [MulEquivClass S B (G₁ × G₂)] (s : S) (P : B)
    (hC : ∀ c d : B, Commute c P → Commute d P → Commute c d)
    (c d : G₁) (hc : Commute c (s P).1) (hd : Commute d (s P).1) : Commute c d := by
  let t : B ≃* G₁ × G₂ := MulEquivClass.toMulEquiv s
  have ht : t P = s P := rfl
  have key : ∀ x : G₁, Commute x (s P).1 → Commute (t.symm (x, 1)) P := by
    intro x hx
    have h : Commute ((x, 1) : G₁ × G₂) (t P) := by
      rw [ht]
      exact Prod.ext hx.eq (by simp)
    have h' := h.map t.symm
    rwa [MulEquiv.symm_apply_apply] at h'
  have h := (hC _ _ (key c hc) (key d hd)).map t
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at h
  exact congrArg Prod.fst h.eq

end Pair

section ClosedOrbit

/-- Let `χ : G ≃* Bˣ` be a continuous isomorphism onto the units of a topological ring `B`. If the
conjugacy orbit `{g⁻¹ x g}` of `x = χ p` under `Bˣ` is closed in `B`, then the conjugacy orbit
map of `p` in `G` is a closed embedding. -/
theorem isClosedEmbedding_orbit_of_isClosed_unitOrbit {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G]
    {B : Type*} [Ring B] [TopologicalSpace B] (χ : G ≃* Bˣ)
    (hχ : Continuous fun g => ((χ g : Bˣ) : B)) (p : G)
    (hS : IsClosed (Set.range fun g : Bˣ => ((g⁻¹ : Bˣ) : B) * (χ p : B) * (g : B))) :
    IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id G) p id) := by
  apply isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id G) continuous_id p
  have hrange : (Set.range fun x : G => twistedConj (MonoidHom.id G) x p) =
      (fun g => ((χ g : Bˣ) : B)) ⁻¹'
        Set.range fun g : Bˣ => ((g⁻¹ : Bˣ) : B) * (χ p : B) * (g : B) := by
    ext y
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨χ x, ?_⟩
      change _ = ((χ (x⁻¹ * p * x) : Bˣ) : B)
      rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul]
    · rintro ⟨g, hg⟩
      refine ⟨χ.symm g, χ.injective (Units.ext ?_)⟩
      change ((χ ((χ.symm g)⁻¹ * p * χ.symm g) : Bˣ) : B) = _
      rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply, Units.val_mul, Units.val_mul, hg]
  rw [hrange]
  exact hS.preimage hχ

/-- The units of a finite-dimensional algebra `B` over a Hausdorff, locally compact, second
countable topological field `P`, with the module topology, form a Hausdorff, locally compact,
second countable space. -/
theorem finiteAlgebraUnits_topology {P : Type*} [Field P] [TopologicalSpace P]
    [IsTopologicalDivisionRing P] [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P]
    {B : Type*} [Ring B] [Algebra P B] [FiniteDimensional P B] [TopologicalSpace B]
    [IsModuleTopology P B] :
    T2Space Bˣ ∧ LocallyCompactSpace Bˣ ∧ SecondCountableTopology Bˣ := by
  let e := (finiteDimensionalCoordinates P B).toHomeomorph
  have : T2Space B := e.isEmbedding.t2Space
  have : LocallyCompactSpace B := e.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology B := e.isEmbedding.secondCountableTopology
  have hval : IsOpenEmbedding (Units.val : Bˣ → B) :=
    finiteAlgebra_isOpenEmbedding_unitsVal (F := P)
  exact ⟨hval.isEmbedding.t2Space, hval.locallyCompactSpace,
    hval.isEmbedding.secondCountableTopology⟩

variable {K : Type*} [Field K] [CharZero K] {P : Type*} [Field P] [Algebra K P]
  [TopologicalSpace P] [IsTopologicalDivisionRing P] [T2Space P]
  {A : Type*} [DivisionRing A] [Algebra K A] [FiniteDimensional K A]
  [TopologicalSpace (P ⊗[K] A)] [IsModuleTopology P (P ⊗[K] A)]

/-- The conjugacy orbit of `1 ⊗ a` under the units of `P ⊗_K A` is closed, for a finite-dimensional
division algebra `A` over a field `K` of characteristic zero and a Hausdorff topological field `P`
over `K`, with the module topology on `P ⊗_K A`. -/
theorem isClosed_unitOrbit_one_tmul (a : A) :
    IsClosed (Set.range fun g : (P ⊗[K] A)ˣ =>
      ((g⁻¹ : (P ⊗[K] A)ˣ) : P ⊗[K] A) * ((1 : P) ⊗ₜ[K] a) * (g : P ⊗[K] A)) := by
  let B := P ⊗[K] A
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing P B
  have : T2Space B := (finiteDimensionalCoordinates P B).toHomeomorph.isEmbedding.t2Space
  have : IsOpenUnits B := ⟨finiteAlgebra_isOpenEmbedding_unitsVal (F := P)⟩
  have hint : IsIntegral K a := IsIntegral.of_finite K a
  have hsep : (minpoly K a).Separable := (minpoly.irreducible hint).separable
  let p := (minpoly K a).map (algebraMap K P)
  have hp : p.Separable := hsep.map
  have hroot : aeval ((1 : P) ⊗ₜ[K] a : B) p = 0 := by
    rw [aeval_map_algebraMap]
    change aeval (Algebra.TensorProduct.includeRight a : B) (minpoly K a) = 0
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  have horbit := isClosedEmbedding_orbitalPoint_of_separable p hp ((1 : P) ⊗ₜ[K] a) hroot
  have hEq : (Set.range fun g : Bˣ => ((g⁻¹ : Bˣ) : B) * ((1 : P) ⊗ₜ[K] a) * (g : B)) =
      Set.range (orbitalPoint ((1 : P) ⊗ₜ[K] a : B)) := by
    ext y
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨leftQuotientMap _ g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := (leftQuotient_isOpenQuotientMap
        (conjugationCentralizer ((1 : P) ⊗ₜ[K] a : B))).surjective q
      exact ⟨g, rfl⟩
  change IsClosed (Set.range fun g : Bˣ => ((g⁻¹ : Bˣ) : B) * ((1 : P) ⊗ₜ[K] a) * (g : B))
  rw [hEq]
  exact horbit.isClosed_range

end ClosedOrbit

section Split

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option hygiene false in
local notation "Gp[" w "]" => PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)

variable (v : Langlands.Global.FinitePlace E) (w : Langlands.Global.FinitePlace F)
  [hw : w.asIdeal.LiesOver v.asIdeal]
  (hsplit : FiniteUnitary.IsSplitPlace E F v)

set_option hygiene false in
local notation "w'" => conjFinitePlace E w

/-- `(E_v ⊗_E A)ˣ ≃ G(F_w) × G(F_{w'})` as topological groups, at a place `v` of `E` split in `F`
with places `w` and `w' = c(w)` above it. Its underlying map is the Library's
`splitFactorPoints`. -/
def splitFactorContinuousEquiv : (v.adicCompletion E ⊗[E] A)ˣ ≃ₜ* Gp[w] × Gp[w'] := by
  let chart (k : FinitePlacesAbove F v) := FiniteAlgebraUnits.affinePointsContinuousEquiv
    (R := k.val.adicCompletion F) (Module.finBasis F A)
  let e : (∀ k : FinitePlacesAbove F v, (k.val.adicCompletion F ⊗[F] A)ˣ) ≃ₜ*
      (∀ k : FinitePlacesAbove F v, Gp[k.val]) :=
    { toMulEquiv := MulEquiv.piCongrRight fun k => (chart k).toMulEquiv.symm
      continuous_toFun := continuous_pi fun k =>
        (chart k).symm.continuous.comp (continuous_apply k)
      continuous_invFun := continuous_pi fun k => (chart k).continuous.comp (continuous_apply k) }
  exact ((PlaceTensor.placeUnitsContinuousEquiv (E := E) (F := F) (A := A) v).trans e).trans
    (pairContinuousEquiv (G := fun k : FinitePlacesAbove F v => Gp[k.1]) ⟨w, hw⟩
      ⟨w', FiniteUnitary.conjPlace_liesOver_of_liesOver v w⟩
      (fun h => (FiniteUnitary.splitPlaceConjugatePair E F v hsplit w hw).1
        (congrArg Subtype.val h))
      (fun k => ((FiniteUnitary.splitPlaceConjugatePair E F v hsplit w hw).2.2 k.1 k.2).imp
        Subtype.ext Subtype.ext))

theorem splitFactorContinuousEquiv_apply (x : (v.adicCompletion E ⊗[E] A)ˣ) :
    splitFactorContinuousEquiv v w hsplit x = splitFactorPoints (A := A) v w hsplit x :=
  rfl

/-- In the coordinates of `splitFactorContinuousEquiv`, the twist `x ↦ σ_v(x)⁻¹` is the exchange
twist of the local component `G(F_{w'}) ≃ G(F_w)` of Clozel's involution. -/
theorem splitFactorContinuousEquiv_twist (x : (v.adicCompletion E ⊗[E] A)ˣ) :
    splitFactorContinuousEquiv v w hsplit (placeFactorTwist D v x) =
      exchangeTwistHom (divisionLocalInvolutionContinuous D w)
        (splitFactorContinuousEquiv v w hsplit x) :=
  Prod.ext (splitFactorPoints_involution_fst D v w hsplit x)
    (splitFactorPoints_involution_snd D v w hsplit x)

theorem splitFactorContinuousEquiv_symm_twist (y : Gp[w] × Gp[w']) :
    (splitFactorContinuousEquiv v w hsplit).symm
        (exchangeTwistHom (divisionLocalInvolutionContinuous D w) y) =
      placeFactorTwist D v ((splitFactorContinuousEquiv v w hsplit).symm y) := by
  apply (splitFactorContinuousEquiv v w hsplit).injective
  rw [ContinuousMulEquiv.apply_symm_apply, splitFactorContinuousEquiv_twist,
    ContinuousMulEquiv.apply_symm_apply]

include hw hsplit in
/-- The twist `x ↦ σ_v(x)⁻¹` of `(E_v ⊗_E A)ˣ` is continuous at a split place. -/
theorem continuous_placeFactorTwist_of_split : Continuous (placeFactorTwist D v) := by
  let s := splitFactorContinuousEquiv (A := A) v w hsplit
  have h : (placeFactorTwist D v : _ → _) =
      s.symm ∘ (exchangeTwist (divisionLocalInvolutionContinuous D w)) ∘ s := by
    funext x
    apply s.injective
    change s (placeFactorTwist D v x) = s (s.symm _)
    rw [ContinuousMulEquiv.apply_symm_apply, splitFactorContinuousEquiv_twist]
    rfl
  rw [h]
  exact s.symm.continuous.comp ((exchangeTwist _).continuous.comp s.continuous)

/-- `U(E_v) ≃ G(F_w)` as topological groups, for the unitary subgroup `U(E_v)` of
`(E_v ⊗_E A)ˣ`: the graph of the inverse of the local involution corresponds to the unitary
points. -/
def splitUnitaryFactorEquiv :
    Gp[w] ≃ₜ* (D.involution.baseChange (v.adicCompletion E)).unitary :=
  fixedPointsContinuousEquiv (θ := exchangeTwistHom (divisionLocalInvolutionContinuous D w))
    (j := exchangeGraph (divisionLocalInvolutionContinuous D w))
    (θ₂ := placeFactorTwist D v)
    (j₂ := (D.involution.baseChange (v.adicCompletion E)).unitary.subtype)
    (splitFactorContinuousEquiv v w hsplit).symm
    (splitFactorContinuousEquiv_symm_twist D v w hsplit)
    (isEmbedding_exchangeGraph _) (exists_exchangeGraph_eq _) (exchangeTwistHom_graph _)
    IsEmbedding.subtypeVal (exists_placeFactorUnitary_eq D v) (placeFactorTwist_unitary D v)

theorem splitUnitaryFactorEquiv_apply (g : Gp[w]) :
    ((splitUnitaryFactorEquiv D v w hsplit g : (D.involution.baseChange
        (v.adicCompletion E)).unitary) : (v.adicCompletion E ⊗[E] A)ˣ) =
      (splitFactorContinuousEquiv v w hsplit).symm
        (exchangeGraph (divisionLocalInvolutionContinuous D w) g) :=
  fixedPointsContinuousEquiv_apply (θ := exchangeTwistHom (divisionLocalInvolutionContinuous D w))
    (j := exchangeGraph (divisionLocalInvolutionContinuous D w))
    (θ₂ := placeFactorTwist D v)
    (j₂ := (D.involution.baseChange (v.adicCompletion E)).unitary.subtype)
    (splitFactorContinuousEquiv v w hsplit).symm
    (splitFactorContinuousEquiv_symm_twist D v w hsplit)
    (isEmbedding_exchangeGraph _) (exists_exchangeGraph_eq _) (exchangeTwistHom_graph _)
    IsEmbedding.subtypeVal (exists_placeFactorUnitary_eq D v) (placeFactorTwist_unitary D v) g

/-- The point `1 ⊗ a` of `(E_v ⊗_E A)ˣ`, for `a` unitary, is the image of the graph point over its
first coordinate `p₁ ∈ G(F_w)`. -/
theorem splitFactorContinuousEquiv_point {a : Aˣ} (ha : a ∈ D.involution.unitary) :
    (splitFactorContinuousEquiv v w hsplit).symm
        (exchangeGraph (divisionLocalInvolutionContinuous D w)
          (splitFactorContinuousEquiv v w hsplit (placeFactorPoint v a)).1) =
      placeFactorPoint v a := by
  have h := splitFactorContinuousEquiv_twist D v w hsplit (placeFactorPoint v a)
  rw [placeFactorTwist_point D ha v] at h
  apply (splitFactorContinuousEquiv (A := A) v w hsplit).injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  generalize splitFactorContinuousEquiv (A := A) v w hsplit (placeFactorPoint v a) = X at h ⊢
  have h2 : X.2 = (divisionLocalInvolutionContinuous D w).symm X.1 :=
    (exchangeTwist_fixed_iff _ X).1 h.symm
  rw [exchangeGraph_apply, ← h2]

/-- `G(F_w)` is Hausdorff, locally compact and second countable. -/
theorem divisionGroupPlace_topology :
    T2Space Gp[w] ∧ LocallyCompactSpace Gp[w] ∧ SecondCountableTopology Gp[w] := by
  have : LocallyCompactSpace (w.adicCompletion F) :=
    Langlands.Global.AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace F w
  have : SecondCountableTopology (w.adicCompletion F) :=
    Langlands.Global.finiteCompletion_secondCountableTopology F w
  obtain ⟨h1, h2, h3⟩ := finiteAlgebraUnits_topology (P := w.adicCompletion F)
    (B := w.adicCompletion F ⊗[F] A)
  let χ := (FiniteAlgebraUnits.affinePointsContinuousEquiv (R := w.adicCompletion F)
    (Module.finBasis F A)).toHomeomorph
  exact ⟨χ.isEmbedding.t2Space, χ.isClosedEmbedding.locallyCompactSpace,
    χ.isEmbedding.secondCountableTopology⟩

/-- In the chart `G(F_w) ≃ (F_w ⊗_F A)ˣ`, the first coordinate of `x` is the `w`-component of `x`
in the decomposition `E_v ⊗_E A ≃ Π_{w ∣ v} F_w ⊗_F A`. -/
theorem splitFactorContinuousEquiv_fst_chart (x : (v.adicCompletion E ⊗[E] A)ˣ) :
    FiniteAlgebraUnits.affinePointsContinuousEquiv (R := w.adicCompletion F) (Module.finBasis F A)
        (splitFactorContinuousEquiv v w hsplit x).1 =
      PlaceTensor.placeUnitsEquiv (K := F) v A x ⟨w, hw⟩ :=
  (FiniteAlgebraUnits.affinePointsContinuousEquiv (R := w.adicCompletion F)
    (Module.finBasis F A)).apply_symm_apply _

/-- In the chart `G(F_w) ≃ (F_w ⊗_F A)ˣ`, the first coordinate of `1 ⊗ a` is `1 ⊗ a`. -/
theorem splitFactorPoint_chart_val (a : Aˣ) :
    ((FiniteAlgebraUnits.affinePointsContinuousEquiv (R := w.adicCompletion F)
        (Module.finBasis F A) (splitFactorContinuousEquiv v w hsplit (placeFactorPoint v a)).1 :
        (w.adicCompletion F ⊗[F] A)ˣ) : w.adicCompletion F ⊗[F] A) =
      (1 : w.adicCompletion F) ⊗ₜ[F] (a : A) := by
  rw [splitFactorContinuousEquiv_fst_chart, PlaceTensor.placeUnitsEquiv_apply]
  exact placeTensorEquiv_one_tmul v (a : A) ⟨w, hw⟩

/-- If the elements of `(E_v ⊗_E A)ˣ` commuting with `1 ⊗ a` commute with each other, so do the
elements of `G(F_w)` commuting with the first coordinate of `1 ⊗ a`. -/
theorem commute_splitFactorPoint {a : Aˣ}
    (hC : ∀ c d : (v.adicCompletion E ⊗[E] A)ˣ, Commute c (placeFactorPoint v a) →
      Commute d (placeFactorPoint v a) → Commute c d) (c d : Gp[w])
    (hc : Commute c (splitFactorContinuousEquiv v w hsplit (placeFactorPoint v a)).1)
    (hd : Commute d (splitFactorContinuousEquiv v w hsplit (placeFactorPoint v a)).1) :
    Commute c d :=
  commute_fst_of_commute (splitFactorContinuousEquiv v w hsplit) _ hC c d hc hd

/-- The first coordinate `p₁ ∈ G(F_w)` of the point `1 ⊗ a` has a closed conjugacy orbit: its
orbit map is a closed embedding. -/
theorem isClosedEmbedding_splitFactorPoint (a : Aˣ) :
    IsClosedEmbedding (twistedOrbitFunction (MonoidHom.id Gp[w])
      (splitFactorContinuousEquiv v w hsplit (placeFactorPoint v a)).1 id) := by
  obtain ⟨h1, h2, h3⟩ := divisionGroupPlace_topology (A := A) w
  let χ : Gp[w] ≃ₜ* (w.adicCompletion F ⊗[F] A)ˣ :=
    FiniteAlgebraUnits.affinePointsContinuousEquiv (R := w.adicCompletion F) (Module.finBasis F A)
  refine isClosedEmbedding_orbit_of_isClosed_unitOrbit χ.toMulEquiv
    (Units.continuous_val.comp χ.continuous) _ ?_
  have hp : ((χ (splitFactorContinuousEquiv v w hsplit (placeFactorPoint v a)).1 :
      (w.adicCompletion F ⊗[F] A)ˣ) : w.adicCompletion F ⊗[F] A) =
      (1 : w.adicCompletion F) ⊗ₜ[F] (a : A) :=
    splitFactorPoint_chart_val v w hsplit a
  change IsClosed (Set.range fun g : (w.adicCompletion F ⊗[F] A)ˣ =>
    ((g⁻¹ : (w.adicCompletion F ⊗[F] A)ˣ) : w.adicCompletion F ⊗[F] A) *
      ((χ (splitFactorContinuousEquiv v w hsplit (placeFactorPoint v a)).1 :
        (w.adicCompletion F ⊗[F] A)ˣ) : w.adicCompletion F ⊗[F] A) *
      (g : w.adicCompletion F ⊗[F] A))
  rw [hp]
  exact isClosed_unitOrbit_one_tmul (K := F) (a : A)

/-- **Stable matching at a split place.** Let `u` be a place of `E` above the prime `q`, split in
`F` as `w` and `w' = c(w)`, and write `(E_u ⊗_E A)ˣ ≃ G(F_w) × G(F_{w'})` and
`U(E_u) ≃ G(F_w)`. For continuous compactly supported `φ` on `G(F_w)` and `ψ` on `G(F_{w'})`, and
Haar measures `mG` on `G(F_w)` and `mH` on `G(F_{w'})` matched by the local component
`c : G(F_{w'}) ≃ G(F_w)` of the involution, the function `φ ⊗ ψ` on `(E_u ⊗_E A)ˣ` and the
convolution `φ * (ψ ∘ c⁻¹)` on `U(E_u)` match stably for the measures carried from `mG × mH` and
`mG`. -/
theorem isPlaceFactorStableMatching_split [FiniteDimensional E A] {a : Aˣ}
    (ha : a ∈ D.involution.unitary) (hreg : JacquetLanglands.IsRegular F A a)
    (q : Langlands.Global.FinitePlace ℚ) (u : FinitePlacesAbove E q)
    [hwu : w.asIdeal.LiesOver u.1.asIdeal] (hsplitu : FiniteUnitary.IsSplitPlace E F u.1)
    {mG : Measure Gp[w]} [mG.IsHaarMeasure] {mH : Measure Gp[w']} [mH.IsHaarMeasure]
    (hm : MeasurePreserving (divisionLocalInvolutionContinuous D w) mH mG)
    (φ : Gp[w] → ℂ) (ψ : Gp[w'] → ℂ) (hφ : Continuous φ) (hψ : Continuous ψ)
    (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ) :
    IsPlaceFactorStableMatching D ha hreg q u
      (Measure.map (splitFactorContinuousEquiv u.1 w hsplitu).symm (mG.prod mH))
      (Measure.map (splitUnitaryFactorEquiv D u.1 w hsplitu) mG)
      (fun x => φ (splitFactorContinuousEquiv u.1 w hsplitu x).1 *
        ψ (splitFactorContinuousEquiv u.1 w hsplitu x).2)
      (fun x => Hecke.convolutionIntegral mG φ (ψ ∘ (divisionLocalInvolutionContinuous D w).symm)
        ((splitUnitaryFactorEquiv D u.1 w hsplitu).symm x)) := by
  intro y₀ hy₀ rD rU gU hgU
  obtain ⟨h1, h2, h3⟩ := divisionGroupPlace_topology (A := A) w
  obtain ⟨h1', h2', h3'⟩ := divisionGroupPlace_topology (A := A) (conjFinitePlace E w)
  let s := splitFactorContinuousEquiv (A := A) u.1 w hsplitu
  let c := divisionLocalInvolutionContinuous D w
  let eH := splitUnitaryFactorEquiv D u.1 w hsplitu
  have : T2Space (u.1.adicCompletion E ⊗[E] A)ˣ := s.toHomeomorph.isEmbedding.t2Space
  have : LocallyCompactSpace (u.1.adicCompletion E ⊗[E] A)ˣ :=
    s.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology (u.1.adicCompletion E ⊗[E] A)ˣ :=
    s.toHomeomorph.isEmbedding.secondCountableTopology
  have h := isStableFibreMatching_exchange c
    (commute_splitFactorPoint u.1 w hsplitu (commute_placeFactorPoint D hreg q u))
    (isClosedEmbedding_splitFactorPoint u.1 w hsplitu a) hm φ ψ hφ hψ hφc hψc
    (exchange_basePoint_mem c _) (exchangeFibreRepresentatives c _)
    (exchangeStableRepresentatives c _) (fun _ => 1) (exchangeStableRepresentatives_conj c _)
  have hφ₂ : (fun x : Gp[w] × Gp[w'] => φ x.1 * ψ x.2) =
      (fun x => φ (s x).1 * ψ (s x).2) ∘ s.symm := by
    funext x
    simp only [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply]
  have hf₂ : Hecke.convolutionIntegral mG φ (ψ ∘ c.symm) =
      (fun x => Hecke.convolutionIntegral mG φ (ψ ∘ c.symm) (eH.symm x)) ∘ eH := by
    funext x
    simp only [Function.comp_apply, ContinuousMulEquiv.symm_apply_apply]
  rw [hφ₂, hf₂] at h
  exact h.of_equiv (continuous_placeFactorTwist_of_split D u.1 w hsplitu) s.symm eH
    (splitFactorContinuousEquiv_symm_twist D u.1 w hsplitu)
    (splitFactorContinuousEquiv_point D u.1 w hsplitu ha)
    (fun g => (splitUnitaryFactorEquiv_apply D u.1 w hsplitu g).symm)
    (placeFactorTwist_involutive D u.1) (placeFactorTwist_point D ha u.1)
    (commute_placeFactorPoint D hreg q u) IsEmbedding.subtypeVal
    (exists_placeFactorUnitary_eq D u.1) (placeFactorTwist_unitary D u.1) hy₀ rD rU gU hgU

end Split

end Langlands.Shimura.HarrisClozel
