import Langlands.Stabilization.Elliptic.GaloisTransfer.PairTorusDescent
import Langlands.Stabilization.Elliptic.GaloisTransfer.PairTorusCoordinatesProof
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.GroupScheme.Torus.FrobeniusConjugate
import Langlands.GroupScheme.Descent.GaloisHom
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.Torus.MultiplicativeTypeGeometry
import Langlands.Ngo.ToralCentralizerProof

/-! # Rational realization of a torus using a regular Lie algebra orbit -/

noncomputable section
namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry Opposite GroupScheme Ngo
open Endoscopy.Weighted Endoscopy.Weighted.StableToralClassProof
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace PairTorusDescent

section Centralizer

variable {K : Type} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]

abbrev point (g : Over.mk (𝟙 _) ⟶ G.X) : Lie.AffinePoints G K := G.constantPoint g _

omit [IsAffineHom G.X.hom] in
theorem point_left (g : Over.mk (𝟙 _) ⟶ G.X) : (point g).left = g.left := by
  change Spec.map (𝟙 (CommRingCat.of K)) ≫ g.left = g.left
  rw [Spec.map_id, Category.id_comp]

theorem centralizes [CharZero K] (p : SplitPinning G) (t : lieKernel p.torus.toGrp K)
    (ht : ∀ i, coord t (p.rootDatum.root i) ≠ 0) (g : Over.mk (𝟙 _) ⟶ G.X)
    (hg : adjoint G K (point g) (toralVector p t) = toralVector p t) :
    p.inclusion ≫ (G.innerIso g).hom = p.inclusion := by
  obtain ⟨E, hE, -⟩ := toralTangent K p.torus p.isSplitTorus
  have hx := hE K t
  have hu : IsUnit ((E K t) (rootDiscriminant K p.rootDatum).val) := by
    let := Fintype.ofFinite p.rootIndex
    rw [rootDiscriminant_val, map_prod, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    rw [hx]
    exact ht i
  obtain ⟨z, hz⟩ := toralCentralizer K G p (.inl ringChar.eq_zero) K t _ hx hu (point g) hg
  let z₀ : Over.mk (𝟙 _) ⟶ p.torus.toGrp.X := Over.homMk z.left (by
    have hw := z.w
    change z.left ≫ p.torus.toGrp.X.hom = Spec.map (𝟙 (CommRingCat.of K)) at hw
    rw [Spec.map_id] at hw
    exact hw)
  have he : z₀ ≫ p.inclusion.hom.hom = g := by
    apply Over.OverMorphism.ext
    exact (congrArg (fun u => u.left) hz).trans (point_left g)
  have hi : (innerIso p.torus.toGrp z₀).hom = 𝟙 _ := by
    apply hom_ext_points
    intro U y
    rw [comp_innerIso_hom, mul_comm (constantPoint p.torus.toGrp z₀ U) y, mul_assoc,
      mul_inv_cancel, mul_one]
    rfl
  rw [← he, ← innerIso_hom_comp, hi, Category.id_comp]

end Centralizer

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]

local notation "β" => algebraBaseMap F K
local notation "C" => GroupScheme.baseChange β
local notation "BC" => CommGroupScheme.baseChange β
local notation "HK" => Functor.obj C H
local notation "P" => Over.mk (𝟙 _) ⟶ Grp.X HK
/-- Geometric sections of the base change as coefficient points. -/
def pointsEquiv (H : GroupScheme (Spec (CommRingCat.of F))) :
    (Over.mk (𝟙 _) ⟶ ((GroupScheme.baseChange (algebraBaseMap F K)).obj H).X) ≃*
      Lie.AffinePoints H K := baseChangeBasePointsEquiv (algebraBaseMap F K) H

local notation "e" => pointsEquiv (K := K) H
local notation "D" => Lie.kernelBaseChangeLinearEquiv F K H K

local instance baseAffine : IsAffineHom (HK).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom β)
  infer_instance

omit [IsAffineHom H.X.hom] in
theorem point_comparison (g : P) : Lie.affineBaseChangeEquiv F K H K (point g) = e g := by
  change Lie.affineBaseChangeEquiv F K H K (point g) = baseChangeBasePointsEquiv β H g
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, point_left, baseChangeBasePointsEquiv_left]

omit [IsAffineHom H.X.hom] in
theorem point_transport (σ : K ≃ₐ[F] K) (g : P) :
    e (descentBasePoint β (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) H g) =
      Lie.affineMap H σ.toAlgHom (e g) := by
  change baseChangeBasePointsEquiv β H (descentBasePoint β (galoisBaseMap F K σ)
    (galoisBaseMap_over F K σ) H g) = Lie.affineMap H σ.toAlgHom (baseChangeBasePointsEquiv β H g)
  apply Over.OverMorphism.ext
  rw [baseChangeBasePointsEquiv_left, descentBasePoint_fst, Lie.affineMap_apply]
  change _ = galoisBaseMap F K σ ≫ (baseChangeBasePointsEquiv β H g).left
  rw [baseChangeBasePointsEquiv_left]

variable (d : GaloisPinningData F K H)

local notation "p" => d.toSplitPinning
local notation "j" => CategoryTheory.Functor.map C d.inclusion
local notation "V" => fun t => D (toralVector p t)

/-- A normalizer comparison on the torus differentiates to the corresponding
comparison in the adjoint representation. -/
theorem normalizer_action (t : lieKernel ((BC).obj d.torus).toGrp K) (n : P)
    (w : (BC).obj d.torus ⟶ (BC).obj d.torus)
    (hn : j ≫ ((HK).innerIso n).hom = CommGroupScheme.groupHom w ≫ j) :
    adjoint H K (e n) (V t) = V (Lie.targetMap (CommGroupScheme.groupHom w) K t) := by
  rw [← point_comparison, ← Lie.kernelBaseChangeLinearEquiv_adjoint]
  apply congrArg D
  rw [show adjoint (HK) K (point n) (toralVector p t) =
    Lie.targetMapLinear ((HK).innerIso n).hom K (toralVector p t) from
      (Lie.targetMapLinear_innerIso _ _ _ _).symm]
  apply Additive.toMul.injective
  change Lie.targetMap ((HK).innerIso n).hom K (Lie.targetMap j K t) =
    Lie.targetMap j K (Lie.targetMap (CommGroupScheme.groupHom w) K t)
  rw [← Lie.targetMap_comp_apply, hn, Lie.targetMap_comp_apply]
  rfl

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}

def comparison {U : CommGroupScheme (Spec (CommRingCat.of F))}
    (u : (BC).obj S ≅ (BC).obj U) (σ : K ≃ₐ[F] K) : (BC).obj U ⟶ (BC).obj U :=
  u.inv ≫ galoisHomTransport σ u.hom

theorem coord_target {U : CommGroupScheme (Spec (CommRingCat.of K))} (w : U ⟶ U)
    (t : lieKernel U.toGrp K) (ξ : characterLattice U) :
    coord (Lie.targetMap (CommGroupScheme.groupHom w) K t) ξ = coord t (w ≫ ξ) := by
  unfold coord
  rw [Lie.characterValue_comp]
  rfl

theorem transport_coord {U : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : (BC).obj S ≅ (BC).obj U) (σ : K ≃ₐ[F] K) (ψ : characterLattice ((BC).obj U)) :
    f.hom ≫ comparison f σ ≫ characterLattice.galoisRepresentation F K U σ ψ =
      characterLattice.galoisRepresentation F K S σ (f.hom ≫ ψ) := by
  unfold comparison
  rw [← Category.assoc, ← Category.assoc, f.hom_inv_id, Category.id_comp, galoisHomTransport_comp]

theorem twist_target (f : (BC).obj S ≅ (BC).obj d.torus)
    (X : characterLattice ((BC).obj S) →ₗ[ℤ] K)
    (hX : ∀ σ : K ≃ₐ[F] K, ∀ χ, X (characterLattice.galoisRepresentation F K S σ χ) = σ (X χ))
    (t : lieKernel ((BC).obj d.torus).toGrp K) (ht : ∀ χ, coord t χ = X (f.hom ≫ χ))
    (σ : K ≃ₐ[F] K) :
    Lie.targetMap (CommGroupScheme.groupHom (comparison f σ)) K t =
      galoisTwist d σ t := by
  apply coord_injective (T := (BC).obj d.torus) d.isSplitTorus
  intro χ
  let ρ := characterLattice.galoisRepresentation F K d.torus
  obtain ⟨ψ, rfl⟩ : ∃ ψ, ρ σ ψ = χ := by
    refine ⟨ρ σ⁻¹ χ, ?_⟩
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [coord_target, ht, transport_coord, hX, coord_galoisTwist, ht]

theorem nonzero {M N : Type} [AddCommGroup M] [AddCommGroup N] (b : M ≃+ N)
    {x : M} (hx : x ≠ 0) : b x ≠ 0 := fun h => hx (b.injective (h.trans (map_zero b).symm))

theorem exists_regular (f : (BC).obj S ≅ (BC).obj d.torus)
    [CharZero F] [IsSepClosure F K] (hS : IsSplitTorus ((BC).obj S).toGrp)
    (hn : ∀ σ : K ≃ₐ[F] K, ∃ n : P, j ≫ ((HK).innerIso n).hom =
      CommGroupScheme.groupHom (comparison f σ) ≫ j) :
    ∃ t : lieKernel ((BC).obj d.torus).toGrp K, (∀ i, coord t (d.rootDatum.root i) ≠ 0) ∧
      ∀ σ : K ≃ₐ[F] K, ∃ n : P, j ≫ ((HK).innerIso n).hom =
        CommGroupScheme.groupHom (comparison f σ) ≫ j ∧
        adjoint H K (e n) (V t) = lieKernelMapLinear H σ.toAlgHom (V t) := by
  let b := characterLattice.congr f.symm
  obtain ⟨X, hX, hreg⟩ := pairTorusCoordinates (K := K) S hS
    (fun i => b (d.rootDatum.root i))
    (fun i => nonzero b (d.rootDatum.ne_zero i))
  obtain ⟨t, ht⟩ := exists_coord d (X.comp b.toIntLinearEquiv.toLinearMap)
  refine ⟨t, fun i => ?_, fun σ => ?_⟩
  · rw [ht]
    exact hreg i
  obtain ⟨n, h⟩ := hn σ
  refine ⟨n, h, ?_⟩
  refine (normalizer_action d t n _ h).trans ?_
  rw [twist_target d f X hX t ht]
  exact (galoisTwist_vector d σ t).symm

theorem conjugates_to_fixed [CharZero F] [IsAlgClosure F K] [LocallyOfFiniteType H.X.hom]
    (hH : IsQuasiSplit H) (t : lieKernel ((BC).obj d.torus).toGrp K)
    (ht : ∀ i, coord t (d.rootDatum.root i) ≠ 0)
    (hstable : ∀ σ : K ≃ₐ[F] K, ∃ n : P,
        adjoint H K (e n) (V t) = lieKernelMapLinear H σ.toAlgHom (V t)) :
    ∃ g : P, ∀ σ : K ≃ₐ[F] K,
      lieKernelMapLinear H σ.toAlgHom (adjoint H K (e g) (V t)) = adjoint H K (e g) (V t) := by
  have horb (σ : K ≃ₐ[F] K) : ∃ u : Lie.AffinePoints H K,
      adjoint H K u (lieKernelMapLinear H σ.toAlgHom (V t)) = V t := by
    obtain ⟨n, hn⟩ := hstable σ
    refine ⟨(e n)⁻¹, ?_⟩
    rw [← hn, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  obtain ⟨Y, u, hu⟩ := quasiSplitRegularLieOrbitRational hH d t ht horb
  have h : adjoint H K u⁻¹ (V t) = lieKernelMapLinear H (Algebra.ofId F K) Y := by
    have hv : adjoint H K u (lieKernelMapLinear H (Algebra.ofId F K) Y) = V t := hu
    rw [← hv, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  refine ⟨(e).symm u⁻¹, fun σ => ?_⟩
  rw [MulEquiv.apply_symm_apply, h, Lie.lieKernelMapLinear_base_fixed]

theorem fixes_of_eq (g u n : P) (x : Additive (lieKernel H K))
    (h : adjoint H K (e u) (adjoint H K (e n) x) = adjoint H K (e g) x) :
    adjoint H K (e (g⁻¹ * (u * n))) x = x := by
  rw [map_mul e, map_inv e, map_mul e, adjoint_mul_apply, adjoint_mul_apply, h,
    adjoint_inv_apply]

theorem comp_conjugate {B : Scheme} {U G : GroupScheme B} (i : U ⟶ G)
    (g u n : Over.mk (𝟙 B) ⟶ G.X)
    (hc : i ≫ (G.innerIso (g⁻¹ * (u * n))).hom = i) :
    i ≫ (G.innerIso n).hom ≫ (G.innerIso u).hom = i ≫ (G.innerIso g).hom := by
  rw [innerIso_mul_hom, innerIso_mul_hom, innerIso_inv_hom,
    ← Category.assoc _ _ (G.innerIso g).inv] at hc
  exact (Iso.comp_inv_eq _).mp hc

theorem fixes_inclusion [CharZero K] (t : lieKernel ((BC).obj d.torus).toGrp K)
    (ht : ∀ i, coord t (d.rootDatum.root i) ≠ 0)
    (z : P) (hz : adjoint H K (e z) (V t) = V t) :
    j ≫ ((HK).innerIso z).hom = j := by
  apply centralizes p t ht
  apply (D).injective
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint, point_comparison]
  exact hz

theorem transported_eq (x : Additive (lieKernel H K)) (g u n : Lie.AffinePoints H K)
    (σ : K ≃ₐ[F] K) (hu : u = Lie.affineMap H σ.toAlgHom g)
    (hg : lieKernelMapLinear H σ.toAlgHom (adjoint H K g x) = adjoint H K g x)
    (hn : adjoint H K n x = lieKernelMapLinear H σ.toAlgHom x) :
    adjoint H K u (adjoint H K n x) = adjoint H K g x := by
  rw [hn, hu, ← adjoint_naturality]
  exact hg

theorem fixes_transported (x : Additive (lieKernel H K)) (g n : P) (σ : K ≃ₐ[F] K)
    (hg : lieKernelMapLinear H σ.toAlgHom (adjoint H K (e g) x) = adjoint H K (e g) x)
    (hn : adjoint H K (e n) x = lieKernelMapLinear H σ.toAlgHom x) :
    adjoint H K (e (g⁻¹ *
      (descentBasePoint β (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) H g * n))) x = x := by
  let u := descentBasePoint β (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) H g
  exact fixes_of_eq g u n x
    (transported_eq x (e g) (e u) (e n) σ (point_transport σ g) hg hn)

theorem conjugate_invariant [CharZero K] (t : lieKernel ((BC).obj d.torus).toGrp K)
    (ht : ∀ i, coord t (d.rootDatum.root i) ≠ 0)
    (g n : P) (σ : K ≃ₐ[F] K)
    (hg : lieKernelMapLinear H σ.toAlgHom (adjoint H K (e g) (V t)) = adjoint H K (e g) (V t))
    (hn : adjoint H K (e n) (V t) = lieKernelMapLinear H σ.toAlgHom (V t)) :
    j ≫ ((HK).innerIso n).hom ≫ ((HK).innerIso
      (descentBasePoint β (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) H g)).hom =
        j ≫ ((HK).innerIso g).hom := by
  let u := descentBasePoint β (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) H g
  apply comp_conjugate j g u n
  apply fixes_inclusion d t ht
  exact fixes_transported (V t) g n σ hg hn

local notation "δ" => descentBaseChangeIso β

omit [IsAffineHom H.X.hom] in
theorem transported_embedding {U : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : U.toGrp ⟶ H) (f : (BC).obj S ⟶ (BC).obj U) (g : P) (σ : K ≃ₐ[F] K) :
    let a := galoisBaseMap F K σ
    let ha := galoisBaseMap_over F K σ
    (GroupScheme.baseChange a).map (CommGroupScheme.groupHom f ≫ (C).map i ≫
      ((HK).innerIso g).hom) ≫ (δ a ha H).hom =
        (δ a ha S.toGrp).hom ≫ CommGroupScheme.groupHom (galoisHomTransport σ f) ≫
          (C).map i ≫ ((HK).innerIso (descentBasePoint β a ha H g)).hom := by
  intro a ha
  have hf : (GroupScheme.baseChange a).map (CommGroupScheme.groupHom f) ≫
      (δ a ha U.toGrp).hom =
      (δ a ha S.toGrp).hom ≫ CommGroupScheme.groupHom (galoisHomTransport σ f) := by
    exact (Iso.inv_comp_eq _).mp rfl
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
    Category.assoc, descentBasePoint_innerIso, ← Category.assoc _ (δ a ha H).hom,
    descentBaseChangeIso_naturality, Category.assoc, ← Category.assoc _ (δ a ha U.toGrp).hom,
    hf, Category.assoc]

theorem transported_comparison {U : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : (BC).obj S ≅ (BC).obj U) (σ : K ≃ₐ[F] K) :
    CommGroupScheme.groupHom f.hom ≫ CommGroupScheme.groupHom (comparison f σ) =
      CommGroupScheme.groupHom (galoisHomTransport σ f.hom) := by
  have h : f.hom ≫ comparison f σ = galoisHomTransport σ f.hom := by
    rw [comparison, Iso.hom_inv_id_assoc]
  exact congrArg CommGroupScheme.groupHom h

theorem descend [IsGalois F K] [IsAffineHom S.X.hom] (f : (BC).obj S ≅ (BC).obj d.torus)
    (g : P) (h : ∀ σ : K ≃ₐ[F] K, ∃ n : P,
      j ≫ ((HK).innerIso n).hom = CommGroupScheme.groupHom (comparison f σ) ≫ j ∧
      j ≫ ((HK).innerIso n).hom ≫ ((HK).innerIso
        (descentBasePoint β (galoisBaseMap F K σ) (galoisBaseMap_over F K σ) H g)).hom =
          j ≫ ((HK).innerIso g).hom) :
    ∃ i : S.toGrp ⟶ H, (C).map i =
      CommGroupScheme.groupHom f.hom ≫ j ≫ ((HK).innerIso g).hom := by
  apply Descent.GaloisHom.exists_hom
  intro σ
  obtain ⟨n, hn, hfix⟩ := h σ
  rw [transported_embedding d.inclusion f.hom g σ, ← transported_comparison f σ,
    Category.assoc, ← Category.assoc (CommGroupScheme.groupHom (comparison f σ)), ← hn,
    Category.assoc, hfix]

end PairTorusDescent

open PairTorusDescent

theorem pairTorusDescent : PairTorusDescentStatement := by
  intro F K _ _ _ _ _ H _ _ hH d S C T hS f h
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have htor : IsTorus S.toGrp := ⟨K, inferInstance, inferInstance, hS⟩
  have : IsAffineHom S.X.hom := htor.isMultiplicativeType.isAffineHom
  obtain ⟨t, ht, hn⟩ := exists_regular d f hS h
  obtain ⟨g, hg⟩ := conjugates_to_fixed d hH t ht fun σ => by
    obtain ⟨n, -, he⟩ := hn σ
    exact ⟨n, he⟩
  suffices ∃ i : S.toGrp ⟶ H, C.map i = CommGroupScheme.groupHom f.hom ≫
      C.map d.inclusion ≫ ((C.obj H).innerIso g).hom by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, g, hi⟩
  apply descend d f g
  intro σ
  obtain ⟨n, hc, he⟩ := hn σ
  exact ⟨n, hc, conjugate_invariant d t ht g n σ (hg σ) he⟩

end Langlands.Stabilization.Elliptic.GaloisTransfer
