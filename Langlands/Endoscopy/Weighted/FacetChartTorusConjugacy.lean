import Langlands.Endoscopy.Weighted.FacetApartmentDescent
import Langlands.Endoscopy.Weighted.FacetChevalleyDescentProof
import Langlands.Endoscopy.Weighted.FacetProjectionProof
import Langlands.Endoscopy.Weighted.FacetRationalTorus
import Langlands.Endoscopy.Weighted.LatticeStabilizerIntegral
import Langlands.Geometry.Building.CocharacterUniformizerEvaluation
import Langlands.GroupScheme.FieldPoints
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof

/-! # Rational comparison with the chart torus over a splitting field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 130000

variable {F l : Type u} [Field F] [Field l] [Algebra F l]

local notation "K" => SeparableClosure F

private theorem descend_values (j : l →ₐ[F] K) {X : Type x} [AddCommGroup X]
    (v : X →+ Additive Kˣ)
    (hv : ∀ σ : K ≃ₐ[F] K, (∀ a : l, σ (j a) = j a) → ∀ χ,
      σ ((v χ).toMul : K) = ((v χ).toMul : K)) :
    ∃ f : X →+ Additive lˣ, ∀ χ, j ((f χ).toMul : l) = ((v χ).toMul : K) := by
  let : Algebra l K := j.toRingHom.toAlgebra
  let : IsScalarTower F l K := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  let : IsGalois l K := IsGalois.tower_top_of_isGalois F l K
  have h (χ : X) : ∃ a : lˣ, j (a : l) = ((v χ).toMul : K) := by
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := l)
      ((v χ).toMul : K)).mpr (fun σ => hv (σ.restrictScalars F) (fun a => σ.commutes a) χ)
    change j a = _ at ha
    exact ⟨Units.mk0 a (fun e => (v χ).toMul.ne_zero (by rw [← ha, e, map_zero])), ha⟩
  choose f hf using h
  refine ⟨{ toFun := fun χ => Additive.ofMul (f χ)
            map_zero' := ?_
            map_add' := ?_ }, hf⟩
  · change f 0 = 1
    apply Units.ext
    apply (show Function.Injective j from j.injective)
    rw [hf, map_zero, toMul_zero, Units.val_one, Units.val_one, map_one]
  · intro χ ψ
    change f (χ + ψ) = f χ * f ψ
    apply Units.ext
    apply (show Function.Injective j from j.injective)
    rw [hf, Units.val_mul, map_mul, hf, hf, map_add, toMul_add, Units.val_mul]

private theorem sections_map {G H : GroupScheme (Spec (CommRingCat.of l))}
    (a : G ⟶ H) (s : rationalPoints G) :
    AffineWeil.sectionsCoeffEquiv l H (rationalPoints.map a s) =
      AffineWeil.sectionsCoeffEquiv l G s ≫ a.hom.hom := by
  apply Over.OverMorphism.ext
  simp only [AffineWeil.sectionsCoeffEquiv_left, rationalPoints.map_apply, Over.comp_left]

private theorem conjugate_map {G T U : GroupScheme (Spec (CommRingCat.of l))}
    {i : T ⟶ G} {b : U ⟶ G} {h : rationalPoints G} {e : T ≅ U}
    (he : i ≫ (G.innerIso h).hom = e.hom ≫ b) (s : rationalPoints T) :
    h * rationalPoints.map i s * h⁻¹ = rationalPoints.map b (rationalPoints.map e.hom s) := by
  have a := congrArg (fun f : T ⟶ G => s ≫ f.hom.hom) he
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    comp_innerIso_hom, constantPoint_self] at a
  exact a

private theorem inverse_map {T U : GroupScheme (Spec (CommRingCat.of l))}
    (e : T ≅ U) (s : rationalPoints U) :
    rationalPoints.map e.hom (rationalPoints.map e.inv s) = s := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc,
    ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  (M : Chart R P) (j : l →ₐ[F] SeparableClosure F)

/-- Extend a section over the splitting field to a geometric point of the chart group. -/
def splittingPoint : rationalPoints (baseChanged F l M.G) →* Lie.AffinePoints M.G K :=
  (Lie.affineMap M.G j).comp ((Lie.affineBaseChangeEquiv F l M.G l).toMonoidHom.comp
    (AffineWeil.sectionsCoeffEquiv l (baseChanged F l M.G)).toMonoidHom)

theorem splittingPoint_injective : Function.Injective (M.splittingPoint j) := by
  let : Algebra l K := j.toRingHom.toAlgebra
  let : IsScalarTower F l K := IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  have hinj : Function.Injective (Lie.affineMap M.G j) :=
    @FieldPoints.affineMap_injective F _ l _ _ K _ _ _ _ M.G
  exact hinj.comp ((Lie.affineBaseChangeEquiv F l M.G l).injective.comp
    (AffineWeil.sectionsCoeffEquiv l (baseChanged F l M.G)).injective)

variable {M j} {p : SplitPinning (baseChanged F l M.G)} {J : LeviCoordinates p D R}

private theorem MatchesTorus.points (hm : M.MatchesTorus j J) (s : rationalPoints p.torus.toGrp) :
    ∃ b, M.splittingPoint j (rationalPoints.map p.inclusion s) = M.point b ∧
      ∀ χ : D.X, j (Lie.characterValue (J.weight χ)
          (AffineWeil.sectionsCoeffEquiv l p.torus.toGrp s) : l) =
        (Lie.characterValue (M.L.weight χ) b : K) := by
  unfold splittingPoint
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, sections_map]
  exact hm _

private theorem point_ext {a b : Lie.AffinePoints M.p.toSplitPinning.torus.toGrp K}
    (h : ∀ χ : D.X, (Lie.characterValue (M.L.weight χ) a : K) =
      (Lie.characterValue (M.L.weight χ) b : K)) : a = b := by
  apply SplitCharacterPoint.ext_of_isSplitTorus (T := M.p.toSplitPinning.torus) M.p.isSplitTorus
  intro ψ
  obtain ⟨χ, rfl⟩ := M.L.weight.surjective ψ
  exact Units.ext (h χ)

private theorem MatchesTorus.direction (hm : M.MatchesTorus j J) (w : D.X →ₗ[ℤ] ℤ) :
    ∃ ν₀ : cocharacterLattice p.torus, ∀ a : lˣ,
      M.splittingPoint j (rationalPoints.map p.inclusion
        (CocharacterUniformizer.cocharacterPoints l p.torus ν₀ a)) =
      M.point (M.directionPoint w (Units.map j.toMonoidHom a)) := by
  obtain ⟨ν₀, hν₀⟩ := p.isSplitTorus.isPerfPair_latticePairing.bijective_right.surjective
    (w.comp J.weight.symm.toLinearMap)
  refine ⟨ν₀, fun a => ?_⟩
  obtain ⟨b, hb, hv⟩ := hm.points (CocharacterUniformizer.cocharacterPoints l p.torus ν₀ a)
  rw [hb]
  apply congrArg M.point
  apply point_ext
  intro χ
  have he : latticePairing _ (J.weight χ) ν₀ = w χ :=
    (LinearMap.congr_fun hν₀ (J.weight χ)).trans (congrArg w (J.weight.symm_apply_apply χ))
  rw [← hv χ, RationalLie.characterValue_sectionsCoeffEquiv,
    CocharacterUniformizer.rationalCharacterEval_cocharacterPoints, he,
    characterValue_directionPoint, ← map_zpow]
  rfl

private theorem MatchesTorus.lift (hm : M.MatchesTorus j J)
    (b : Lie.AffinePoints M.p.toSplitPinning.torus.toGrp K)
    (hv : ∀ σ : K ≃ₐ[F] K, (∀ a : l, σ (j a) = j a) → ∀ χ : D.X,
      σ (Lie.characterValue (M.L.weight χ) b : K) = (Lie.characterValue (M.L.weight χ) b : K)) :
    ∃ s, M.splittingPoint j (rationalPoints.map p.inclusion s) = M.point b := by
  let v : D.X →+ Additive Kˣ :=
    { toFun := fun χ => Additive.ofMul (Lie.characterValue (M.L.weight χ) b)
      map_zero' := by rw [map_zero, Lie.characterValue_zero]; rfl
      map_add' := fun χ ψ => by
        change Additive.ofMul _ = Additive.ofMul
          (Lie.characterValue (M.L.weight χ) b * Lie.characterValue (M.L.weight ψ) b)
        apply congrArg Additive.ofMul
        rw [map_add]
        unfold Lie.characterValue
        rw [← map_mul]
        exact congrArg _ (comp_groupHom_add b _ _) }
  obtain ⟨f, hf⟩ := descend_values j v hv
  obtain ⟨s, hs⟩ := exists_torus_characterValue_eq p.isSplitTorus
    (f.comp J.weight.symm.toLinearMap.toAddMonoidHom)
  let z := (AffineWeil.sectionsCoeffEquiv l p.torus.toGrp).symm s
  obtain ⟨a, ha, h⟩ := hm.points z
  refine ⟨z, ha.trans (congrArg M.point (point_ext fun χ => ?_))⟩
  rw [← h χ, show AffineWeil.sectionsCoeffEquiv l p.torus.toGrp z = s from
    MulEquiv.apply_symm_apply _ _, hs]
  change j ((f (J.weight.symm (J.weight χ))).toMul : l) = _
  rw [J.weight.symm_apply_apply]
  exact hf χ

variable {t : Transport R k} {N : ℕ}

private theorem RationalOver.mem_inclusion (hr : M.RationalOver j)
    (hg : WaldspurgerGood N (ringChar k)) (hrank : Module.finrank ℤ D.X ≤ N)
    (ht : M.Realizes t) (hm : M.MatchesTorus j J) (g : rationalPoints (baseChanged F l M.G))
    (b : Lie.AffinePoints M.p.toSplitPinning.torus.toGrp K)
    (hb : M.point b = M.splittingPoint j g) :
    ∃ s, rationalPoints.map p.inclusion s = g := by
  suffices ∃ s, M.splittingPoint j (rationalPoints.map p.inclusion s) = M.point b by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, M.splittingPoint_injective j (hs.trans hb)⟩
  apply hm.lift
  intro σ hσ
  have hfix : σ • M.point b = M.point b := by
    rw [hb]
    change Lie.affineMap M.G σ.toAlgHom (Lie.affineMap M.G j _) = Lie.affineMap M.G j _
    rw [← Lie.affineMap_comp, show σ.toAlgHom.comp j = j from AlgHom.ext hσ]
  obtain ⟨b', hb', h⟩ := hr.torus hg hrank ht σ hσ b
  have he := WeightImage.point_injective M (hb'.symm.trans hfix)
  rwa [he] at h

/-- A single conjugator identifies the rational points of a maximal split torus
with those lying in the geometric chart torus. It also lifts every labelled
integral direction as a cocharacter over the splitting field. -/
theorem RationalOver.torusConjugacy (hr : M.RationalOver j)
    (hg : WaldspurgerGood N (ringChar k)) (hrank : Module.finrank ℤ D.X ≤ N)
    (ht : M.Realizes t) {T : CommGroupScheme (Spec (CommRingCat.of l))}
    (i : T.toGrp ⟶ baseChanged F l M.G) (hi : IsMaximalSplitTorus i) :
    ∃ h : rationalPoints (baseChanged F l M.G),
      (∀ g, (∃ s, h * rationalPoints.map i s * h⁻¹ = g) ↔ ∃ b, M.point b = M.splittingPoint j g) ∧
      ∀ w : D.X →ₗ[ℤ] ℤ, ∃ ν : cocharacterLattice T, ∀ a : lˣ,
        M.splittingPoint j (h * rationalPoints.map i
          (CocharacterUniformizer.cocharacterPoints l T ν a) * h⁻¹) =
        M.point (M.directionPoint w (Units.map j.toMonoidHom a)) := by
  obtain ⟨q, L, hm⟩ := M.exists_matchesTorus j (hr.torus hg hrank ht)
  have red : IsConnectedReductive (baseChanged F l M.G) :=
    M.redG.baseChange_fieldPoint (algebraBaseMap F l)
  obtain ⟨h, e, he⟩ := (maximalSplitTorusConjugacy l _ red).1 T q.torus i q.inclusion hi
    (q.isMaximalTorus.isMaximalSplitTorus q.isSplitTorus)
  refine ⟨h, fun g => ⟨?_, ?_⟩, fun w => ?_⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨b, hb, _⟩ := hm.points (rationalPoints.map e.hom s)
    rw [conjugate_map he]
    exact ⟨b, hb.symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨s, hs⟩ := hr.mem_inclusion hg hrank ht hm g b hb
    exact ⟨rationalPoints.map e.inv s, by rw [conjugate_map he, inverse_map, hs]⟩
  · obtain ⟨ν₀, hν₀⟩ := hm.direction w
    refine ⟨Additive.ofMul (CommGroupScheme.groupHom ν₀ ≫ e.inv), fun a => ?_⟩
    have hν : CocharacterUniformizer.cocharacterPoints l T
        (Additive.ofMul (CommGroupScheme.groupHom ν₀ ≫ e.inv)) a =
        rationalPoints.map e.inv (CocharacterUniformizer.cocharacterPoints l q.torus ν₀ a) := by
      change _ ≫ (CommGroupScheme.groupHom ν₀ ≫ e.inv).hom.hom = (_ ≫ _) ≫ e.inv.hom.hom
      rw [Grp.comp_hom_hom, Category.assoc]
    rw [hν, conjugate_map he, inverse_map]
    exact hν₀ a

end Langlands.Endoscopy.Weighted.Facet.Chart
