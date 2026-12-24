import Langlands.Endoscopy.Weighted.FacetSplitRootMapsBaseChange
import Langlands.Endoscopy.Weighted.FacetChart
import Langlands.Endoscopy.Weighted.FacetSplitChart
import Langlands.Endoscopy.Weighted.PinnedNormalizerWord
import Langlands.Endoscopy.Weighted.LocalModelChamber
import Langlands.Endoscopy.Weighted.TorusGaloisTransport
import Langlands.GroupScheme.Reductive.PinningFieldBaseChange
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.SimplyConnected.TrivialStarInnerTwist

/-! # Ingredients of the split word model

General facts used to build a split chart over a field `k` from a chart over a
local field: reducedness and Levi coordinates move along equivalences of root
data, a split pinning over `k` gives Galois pinning data over any extension with
trivial Galois action, Galois coefficient transport on the tangent space of a
split torus, the identity of a chart's roots with the reflection words of its
simple roots, and the Galois invariance of root vectors of split charts that come
from vectors and points over `k`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj Langlands.Endoscopy.Weighted.GeometricLie

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

namespace SplitWordModel

/-! ### Root data -/

section RootData

variable {J J' M M' N N' : Type*} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup N]
  [AddCommGroup N']

/-- A root datum equivalent to a reduced root datum is reduced. -/
theorem isReduced_of_equiv {P : RootDatum J M N} {P' : RootDatum J' M' N'} [P.IsReduced]
    (e : RootPairing.Equiv P P') : P'.IsReduced where
  eq_or_eq_neg i j h := by
    let f := e.weightEquiv
    have hr (a : J') : P'.root a = f (P.root (e.indexEquiv.symm a)) := by
      rw [RootPairing.Equiv.weightEquiv_apply, RootPairing.Hom.root_weightMap_apply,
        Equiv.apply_symm_apply]
    have he : ![P'.root i, P'.root j] = f ∘ ![P.root (e.indexEquiv.symm i),
        P.root (e.indexEquiv.symm j)] := by
      funext a
      fin_cases a
      · exact hr i
      · exact hr j
    rw [he] at h
    have hdep : ¬ LinearIndependent ℤ ![P.root (e.indexEquiv.symm i),
        P.root (e.indexEquiv.symm j)] :=
      fun hi => h (hi.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective))
    rw [hr i, hr j]
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) _ _ hdep with hi | hi
    · exact Or.inl (congrArg f hi)
    · exact Or.inr ((congrArg f hi).trans (f.map_neg _))

end RootData

/-! ### Levi coordinates -/

section Levi

universe u₁ u₂

variable {K₁ : Type u₁} [Field K₁] {M₁ : GroupScheme (Spec (CommRingCat.of K₁))}
  [IsAffineHom M₁.X.hom] {K₂ : Type u₂} [Field K₂]
  {M₂ : GroupScheme (Spec (CommRingCat.of K₂))} [IsAffineHom M₂.X.hom]
  {p₁ : SplitPinning M₁} {p₂ : SplitPinning M₂} {D : BasedDatum} {S : Set D.I}

/-- Levi coordinates transported along an equivalence of the root data of two
split pinnings. -/
def transportLevi (L : LeviCoordinates p₁ D S)
    (e : RootPairing.Equiv p₁.rootDatum p₂.rootDatum) : LeviCoordinates p₂ D S where
  weight := L.weight.trans e.weightEquiv
  index := e.indexEquiv.symm.trans L.index
  root i := by
    change e.weightEquiv (L.weight (D.datum.root (L.index (e.indexEquiv.symm i)))) = _
    rw [L.root, RootPairing.Equiv.weightEquiv_apply, RootPairing.Hom.root_weightMap_apply,
      Equiv.apply_symm_apply]
  pairing i χ := by
    change p₂.rootDatum.toLinearMap (e.weightEquiv (L.weight χ)) (p₂.rootDatum.coroot i) =
      D.datum.toLinearMap χ (D.datum.coroot (L.index (e.indexEquiv.symm i)))
    rw [RootPairing.Equiv.toLinearMap_weightEquiv, ← L.pairing,
      RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply]

theorem transportLevi_weight (L : LeviCoordinates p₁ D S)
    (e : RootPairing.Equiv p₁.rootDatum p₂.rootDatum) (χ : D.X) :
    (transportLevi L e).weight χ = e.weightEquiv (L.weight χ) := rfl

theorem transportLevi_index (L : LeviCoordinates p₁ D S)
    (e : RootPairing.Equiv p₁.rootDatum p₂.rootDatum) (i : p₂.rootIndex) :
    (transportLevi L e).index i = L.index (e.indexEquiv.symm i) := rfl

end Levi

/-! ### Galois pinning data of a split pinning -/

section Galois

universe u

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom]

local instance galoisPinningBaseChangeAffine (K : Type u) [Field K] [Algebra k K] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- The Galois pinning data over an extension `K` of `k` given by a split pinning
over `k`: the torus and its inclusion over `k`, and the extended pinning over `K`. -/
def galoisPinning (q : SplitPinning G) (K : Type u) [Field K] [Algebra k K] :
    GaloisPinningData k K G :=
  let qE := q.baseChangeField (K := K)
  { torus := q.torus
    inclusion := q.inclusion
    isConnectedReductive := qE.isConnectedReductive
    isSplitTorus := qE.isSplitTorus
    isMaximalTorus := qE.isMaximalTorus
    rootIndex := qE.rootIndex
    rootDatum := qE.rootDatum
    isRootDatum := qE.isRootDatum
    isReduced := qE.isReduced
    base := qE.base
    pinning := qE.pinning }

theorem galoisPinning_toSplitPinning (q : SplitPinning G) (K : Type u) [Field K]
    [Algebra k K] : (galoisPinning q K).toSplitPinning = q.baseChangeField (K := K) := rfl

/-- The Galois action on the root datum of the Galois pinning data of a split
pinning is trivial: the torus is split over `k`. -/
theorem galoisPinning_galoisAction [LocallyOfFiniteType G.X.hom] (q : SplitPinning G)
    (K : Type u) [Field K] [Algebra k K] (σ : K ≃ₐ[k] K) :
    (galoisPinning q K).galoisAction σ = 1 := by
  apply StarActionIndependence.equiv_ext_of_weightMap
  intro χ
  rw [StarActionIndependence.galoisAction_weightMap_apply]
  exact TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus q.torus q.isSplitTorus σ χ

/-- The root vectors of the extended pinning are the extensions of the root
vectors over `k`. -/
theorem kernelBaseChange_rootVector [LocallyOfFiniteType G.X.hom] (q : SplitPinning G)
    (K : Type u) [Field K] [Algebra k K] (a : q.base.support) :
    Lie.kernelBaseChangeLinearEquiv k K G K
        ((q.baseChangeField (K := K)).pinning.rootVector (q.baseChangeSimpleEquiv (F := K) a)) =
      lieKernelMapLinear G (Algebra.ofId k K) (q.pinning.rootVector a) := by
  rw [SplitPinning.baseChangeField_rootVector, Lie.schemeScalarExtension_tmul, one_smul]
  exact LinearEquiv.apply_symm_apply _ _

end Galois

/-! ### Galois transport of split torus tangent vectors -/

section TorusGalois

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) T
local notation "bc" => GroupScheme.baseChange (algebraBaseMap F K)

/-- Coefficient transport of a tangent vector of the extended torus, through the
torus over `F`. -/
def torusTangent (σ : K ≃ₐ[F] K) (ξ : lieKernel (TK).toGrp K) : lieKernel (TK).toGrp K :=
  (Lie.kernelBaseChangeEquiv F K T.toGrp K).symm
    (lieKernelMap T.toGrp σ.toAlgHom (Lie.kernelBaseChangeEquiv F K T.toGrp K ξ))

theorem affineBaseChangeEquiv_torusTangent (σ : K ≃ₐ[F] K) (ξ : lieKernel (TK).toGrp K) :
    Lie.affineBaseChangeEquiv F K T.toGrp (DualNumber K) (torusTangent T σ ξ).val =
      Lie.affineMap T.toGrp (GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of F) σ.toAlgHom)
        (Lie.affineBaseChangeEquiv F K T.toGrp (DualNumber K) ξ.val) :=
  congrArg Subtype.val (MulEquiv.apply_symm_apply (Lie.kernelBaseChangeEquiv F K T.toGrp K)
    (lieKernelMap T.toGrp σ.toAlgHom (Lie.kernelBaseChangeEquiv F K T.toGrp K ξ)))

/-- The Galois-transported character takes the transported tangent vector to
the Galois conjugate of the tangent coordinate. -/
theorem torusTangent_character (σ : K ≃ₐ[F] K) (χ : characterLattice TK)
    (ξ : lieKernel (TK).toGrp K) :
    (Lie.characterValue (characterLattice.galoisRepresentation F K T σ χ)
      (torusTangent T σ ξ).val : DualNumber K).snd =
      σ (Lie.characterValue χ ξ.val : DualNumber K).snd := by
  let f : DualNumber K →ₐ[K] Lie.GaloisTestAlgebra σ (DualNumber K) := {
    toRingHom := (GeneralLinear.DualNumber.coefficientAlgMap
      (R := CommRingCat.of F) σ.toAlgHom).toRingHom
    commutes' a := TrivSqZeroExt.ext rfl (map_zero σ) }
  have hp : Lie.galoisTestPoint F K σ (DualNumber K) T.toGrp (torusTangent T σ ξ).val =
      Lie.affineMap (TK).toGrp f ξ.val := by
    apply (Lie.affineBaseChangeEquiv F K T.toGrp
      (Lie.GaloisTestAlgebra σ (DualNumber K))).injective
    refine (Lie.affineBaseChangeEquiv_galoisTestPoint F K σ (DualNumber K) T.toGrp _).trans ?_
    refine (affineBaseChangeEquiv_torusTangent T σ ξ).trans ?_
    exact (Lie.affineBaseChangeEquiv_naturality F K T.toGrp f ξ.val).symm
  rw [Lie.characterValue_galoisRepresentation, hp,
    CoordinateWeights.characterValue_affineMap]
  rfl

variable {M : GroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ M)

/-- The Galois action on the geometric Lie algebra carries the image of a torus
tangent vector to the image of its transport. -/
theorem galois_toral [IsAffineHom M.X.hom] (σ : K ≃ₐ[F] K) (ξ : lieKernel (TK).toGrp K) :
    Lie.baseChangeGaloisEquiv F K M σ (Additive.ofMul (Lie.targetMap ((bc).map i) K ξ)) =
      Additive.ofMul (Lie.targetMap ((bc).map i) K (torusTangent T σ ξ)) := by
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.symm_apply_eq]
  apply Additive.toMul.injective
  apply Subtype.ext
  have key : Lie.affineMap M (GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of F) σ.toAlgHom)
        (Lie.affineBaseChangeEquiv F K M (DualNumber K) (ξ.val ≫ ((bc).map i).hom.hom)) =
      Lie.affineBaseChangeEquiv F K M (DualNumber K)
        ((torusTangent T σ ξ).val ≫ ((bc).map i).hom.hom) := by
    rw [affineBaseChangeEquiv_comp_baseChange F K i ξ.val,
      affineBaseChangeEquiv_comp_baseChange F K i (torusTangent T σ ξ).val,
      affineBaseChangeEquiv_torusTangent]
    exact Facet.affineMap_comp_hom T i _ _
  exact key

end TorusGalois

/-! ### The roots of a chart given by words -/

section Chart

universe i x y r v

variable {D : BasedDatum.{i,x,y}} {W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

attribute [local instance] Facet.affineBaseChange Facet.rootsFinite

/-- When the root vectors of a chart are given by words, every root of the
ambient datum indexed by the chart is the reflection word of its starting simple
root. -/
theorem chart_root_eq_reflectionWord {C : Facet.Chart W P} {w : Facet.Words W}
    (h : C.FromWords w) (a : W) :
    D.datum.root a.val = Facet.InitialExpansion.reflectionWord
      ((w.word a).map fun j => j.val.val) (D.datum.root (w.start a).val.val) := by
  obtain ⟨b, m, hidx, hraw⟩ := h
  have : LocallyOfFiniteType
      ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj C.G).X.hom := by
    change LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd C.G.X.hom (algebraBaseMap F (SeparableClosure F)))
    infer_instance
  apply C.L.weight.injective
  have hl : ((w.word a).map fun j => ((b j).val : C.p.toSplitPinning.rootIndex)).map
      (fun j => (C.L.index j : D.I)) = (w.word a).map fun j => j.val.val := by
    rw [List.map_map]
    exact List.map_congr_left fun j _ => congrArg Subtype.val (hidx j)
  have hs : C.L.weight (D.datum.root (w.start a).val.val) =
      C.p.toSplitPinning.rootDatum.root (b (w.start a)).val := by
    rw [← C.L.root, hidx]
  rw [← hl, Facet.InitialExpansion.weight_reflectionWord, hs, List.map_map]
  apply PinnedWord.eq_of_mem_weightSpace (C.nonzero a) (C.mem a)
  rw [hraw a]
  exact KostantRootMaps.simpleWord_mem_weightSpace m b (w.word a)
    (C.p.pinning.rootVector_mem (b (w.start a)))

end Chart

/-! ### Rational root vectors of split charts -/

section SplitChartRoot

universe i x y r

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k

attribute [local instance] Facet.splitAffineBaseChange Facet.splitRootsFinite

/-- A root vector of a split chart that is obtained by conjugating the extension
of a Lie vector over `k` by the extension of a point over `k` is Galois fixed. -/
theorem splitChart_root_fixed (C : Facet.SplitChart R k) (a : R)
    (P : Lie.AffinePoints ((GroupScheme.baseChange (algebraBaseMap k kbar)).obj C.G) kbar)
    (P₀ : Lie.AffinePoints C.G k)
    (v : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k kbar)).obj C.G) kbar))
    (v₀ : Additive (lieKernel C.G k))
    (hraw : C.raw a = adjoint _ kbar P v)
    (hP : Lie.affineBaseChangeEquiv k kbar C.G kbar P =
      Lie.affineMap C.G (Algebra.ofId k kbar) P₀)
    (hv : Lie.kernelBaseChangeLinearEquiv k kbar C.G kbar v =
      lieKernelMapLinear C.G (Algebra.ofId k kbar) v₀)
    (σ : Gal(kbar/k)) : σ • C.root a = C.root a := by
  show lieKernelMapLinear C.G σ.toAlgHom (C.root a) = C.root a
  rw [Facet.SplitChart.root, hraw, Lie.kernelBaseChangeLinearEquiv_adjoint, hP, hv,
    ← adjoint_naturality]
  exact Lie.lieKernelMapLinear_base_fixed k kbar C.G _ σ

end SplitChartRoot

end SplitWordModel

end Langlands.Endoscopy.Weighted
