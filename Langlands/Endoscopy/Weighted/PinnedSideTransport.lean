import Langlands.Endoscopy.Weighted.FacetTransportGalois
import Langlands.Endoscopy.Weighted.TorusGaloisTransport
import Langlands.Endoscopy.Weighted.PinnedNormalizerWord

/-! # Galois action on one pinned chart through a factored correction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

namespace PinnedData

variable (C : PinnedData R P)

/-- The Galois action on the root datum acts on weights through the Galois
representation on the characters of the torus over `F`. -/
theorem weightEquiv_galoisAction (σ : Gal(K/F))
    (χ : characterLattice C.p.toSplitPinning.torus) :
    (C.p.galoisAction σ).weightEquiv χ =
      characterLattice.galoisRepresentation F K C.p.torus σ χ := by
  rw [RootPairing.Equiv.weightEquiv_apply]
  exact congrArg (fun g => g χ)
    (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus_weightMap F K
      C.p.inclusion C.p.isSplitTorus C.p.isMaximalTorus.2.1 C.p.isRootDatum σ)

/-- A torus point acts on a weight vector by the value of the weight. -/
theorem adjoint_torus {χ : characterLattice C.p.toSplitPinning.torus}
    {X : Additive (lieKernel (extG C.G) K)}
    (hX : X ∈ weightSpace C.p.toSplitPinning.inclusion χ)
    (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    adjoint (extG C.G) K (t ≫ C.p.toSplitPinning.inclusion.hom.hom) X =
      (Lie.characterValue χ t : K) • X := by
  have h := hX K t
  have hid : ∀ Y : Additive (lieKernel (extG C.G) K),
      lieKernelMapLinear (extG C.G) (Algebra.ofId (CommRingCat.of K) K) Y = Y := by
    intro Y
    apply Additive.toMul.injective
    rw [lieKernelMapLinear_toMul]
    exact lieKernelMap_id (extG C.G) (Additive.toMul Y)
  rw [hid] at h
  exact h

/-- Points of the torus commute. -/
theorem torus_comm (s t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    (s ≫ C.p.toSplitPinning.inclusion.hom.hom) * (t ≫ C.p.toSplitPinning.inclusion.hom.hom) =
      (t ≫ C.p.toSplitPinning.inclusion.hom.hom) * (s ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
  let : CommGroup (Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) := Hom.commGroup
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm s t]

/-- Galois transport of a point of the embedded torus. -/
theorem smul_torusPoint (σ : Gal(K/F))
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    σ • Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) =
      Lie.affineBaseChangeEquiv F K C.G K
        (torusPoint C.p.torus σ h ≫ C.p.toSplitPinning.inclusion.hom.hom) :=
  smul_torus C.p.torus C.p.inclusion σ h

/-- Galois transport of a toral tangent vector. -/
theorem galois_toralVector (σ : Gal(K/F))
    (ξ : lieKernel C.p.toSplitPinning.torus.toGrp K) :
    Lie.baseChangeGaloisEquiv F K C.G σ (toralVector C.p.toSplitPinning ξ) =
      toralVector C.p.toSplitPinning (torusTangent C.p.torus σ ξ) :=
  galois_toral C.p.torus C.p.inclusion σ ξ

variable (hw : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : SeparableClosure F))
  (σ : Gal(SeparableClosure F/F))
  (z : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F))
  (l : List C.p.base.support)
  (hc : C.cocycle σ = (z ≫ C.p.toSplitPinning.inclusion.hom.hom) * (l.map C.m.simpleLift).prod)
  (W : D.X ≃ₗ[ℤ] D.X)
  (hW : ∀ χ : D.X, C.L.weight (W χ) =
    simpleWord C.p.toSplitPinning l • (C.p.galoisAction σ).weightEquiv (C.L.weight χ))

include hw hc hW in
/-- The torus clause for a factored correction. -/
theorem torus_transport (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    ∃ h' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      σ • (C.g * Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) *
          C.g⁻¹) =
        C.g * Lie.affineBaseChangeEquiv F K C.G K (h' ≫ C.p.toSplitPinning.inclusion.hom.hom) *
          C.g⁻¹ ∧
      ∀ χ : D.X, σ (Lie.characterValue (C.L.weight χ) h : K) =
        (Lie.characterValue (C.L.weight (W χ)) h' : K) := by
  obtain ⟨t', ht', hχ⟩ := PinnedWord.word_conj C.m hw l (torusPoint C.p.torus σ h)
  refine ⟨t', ?_, fun χ => ?_⟩
  · have hs : ∀ x y : GeometricLie.Points K C.G, σ • (x * y) = σ • x * σ • y :=
      fun x y => map_mul (Lie.affineMap C.G σ.toAlgHom) x y
    have hi : ∀ x : GeometricLie.Points K C.G, σ • x⁻¹ = (σ • x)⁻¹ :=
      fun x => map_inv (Lie.affineMap C.G σ.toAlgHom) x
    have key : C.cocycle σ * (torusPoint C.p.torus σ h ≫ C.p.toSplitPinning.inclusion.hom.hom) *
        (C.cocycle σ)⁻¹ = t' ≫ C.p.toSplitPinning.inclusion.hom.hom := by
      rw [hc]
      calc _ = (z ≫ C.p.toSplitPinning.inclusion.hom.hom) *
            ((l.map C.m.simpleLift).prod *
              (torusPoint C.p.torus σ h ≫ C.p.toSplitPinning.inclusion.hom.hom) *
              (l.map C.m.simpleLift).prod⁻¹) * (z ≫ C.p.toSplitPinning.inclusion.hom.hom)⁻¹ := by
            group
        _ = _ := by rw [ht', C.torus_comm z t', mul_inv_cancel_right]
    rw [hs, hs, hi, smul_g, smul_torusPoint, ← key, map_mul, map_mul, map_inv]
    group
  · rw [← torusPoint_character, ← hχ, hW, weightEquiv_galoisAction]

include hw hc hW in
/-- The tangent clause for a factored correction. -/
theorem toral_transport (X : ToralPoint D K) (ξ ξ'' : lieKernel C.p.toSplitPinning.torus.toGrp K)
    (hξ : IsToralTangent ξ (C.L.coordinates X))
    (hξ'' : IsToralTangent ξ'' (C.L.coordinates (changePoint W (galoisValues σ) X))) :
    σ • adjoint C.G K C.g
        (Lie.kernelBaseChangeLinearEquiv F K C.G K (toralVector C.p.toSplitPinning ξ)) =
      adjoint C.G K C.g
        (Lie.kernelBaseChangeLinearEquiv F K C.G K (toralVector C.p.toSplitPinning ξ'')) := by
  obtain ⟨ξ', h₁, c₁⟩ := PinnedWord.word_toral C.m hw l (torusTangent C.p.torus σ ξ)
  rw [smul_adjoint, galois_toralVector, hc, map_mul, Module.End.mul_apply, h₁,
    toralVector_fixed]
  have ht : IsToralTangent ξ' (C.L.coordinates (changePoint W (galoisValues σ) X)) := by
    intro ψ
    obtain ⟨χ, rfl⟩ := C.L.weight.surjective ψ
    obtain ⟨χ₀, rfl⟩ := W.surjective χ
    rw [LeviCoordinates.coordinates_apply, hW, c₁, weightEquiv_galoisAction,
      torusTangent_character, ← hξ, LeviCoordinates.coordinates_apply]
    simp [changePoint, weylPoint, galoisValues]
  rw [IsToralTangent.eq_of_isSplitTorus C.p.toSplitPinning.isSplitTorus ht hξ'']

include hw hc in
/-- The root clause for a factored correction, given the comparison of the
transported word vector with a word vector of the chart. -/
theorem root_transport (hL : PinnedLiftGaloisStatement.{u}) {w : Words R}
    (e : C.Expansion w) (hσ : KostantGalois.PreservesPinning σ C.p) (a a' : R) (ε : K)
    (hε : adjoint (extG C.G) K
        ((l ++ ((w.word a).map e.b).map (C.simplePerm σ hσ)).map C.m.simpleLift).prod
        (C.p.pinning.rootVector (C.simplePerm σ hσ (e.b (w.start a)))) =
      ε • C.vector w e.b a') :
    σ • e.chart.root a =
      ((Lie.characterValue (C.L.weight (D.datum.root a')) z : K) * ε) • e.chart.root a' := by
  change σ • adjoint C.G K C.g (Lie.kernelBaseChangeLinearEquiv F K C.G K (C.vector w e.b a)) =
    _ • adjoint C.G K C.g (Lie.kernelBaseChangeLinearEquiv F K C.G K (C.vector w e.b a'))
  rw [smul_adjoint, ← map_smul, ← map_smul]
  congr 2
  have hv : C.vector w e.b a = adjoint (extG C.G) K (((w.word a).map e.b).map C.m.simpleLift).prod
      (C.p.pinning.rootVector (e.b (w.start a))) := by
    rw [List.map_map]
    rfl
  have hm : ∀ (M₁ M₂ : Lie.AffinePoints (extG C.G) K) (v : Additive (lieKernel (extG C.G) K)),
      adjoint (extG C.G) K M₁ (adjoint (extG C.G) K M₂ v) = adjoint (extG C.G) K (M₁ * M₂) v :=
    fun _ _ _ => by rw [map_mul, Module.End.mul_apply]
  rw [hv, C.galois_vector hL hw σ hσ, hc, map_mul, Module.End.mul_apply,
    hm (l.map C.m.simpleLift).prod, ← List.prod_append, ← List.map_append, hε, map_smul,
    C.adjoint_torus (e.mem a'), smul_smul, mul_comm ε]

end PinnedData
end Langlands.Endoscopy.Weighted.Facet
