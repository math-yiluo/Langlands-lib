import Langlands.Endoscopy.Weighted.DiagramWeylMove
import Langlands.Endoscopy.Weighted.DiagramPinnedNormalizer
import Langlands.Endoscopy.Weighted.DiagramPinnedNormalizerProof
import Langlands.Endoscopy.Weighted.DiagramTorsionCoordinateProof
import Langlands.Endoscopy.Weighted.IntegralFixedCosetCompletedProof
import Langlands.Endoscopy.Weighted.FixedNeutralPoints
import Langlands.Endoscopy.Weighted.HenselianFixedCosetReduction
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.Endoscopy.Weighted.CentralizerConjugation
import Langlands.GroupScheme.Rational.DerivedCoverNormalizerLift
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.GroupScheme.Rational.BruhatContractionReduction
import Langlands.GroupScheme.Rational.TorusNormalizer
import Langlands.GroupScheme.Dynamic.Functoriality
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Derived.MaximalTorusProductCentralizerReduction
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.Endoscopy.Weighted.DiagramLieCoverLift
import Langlands.GroupScheme.Torus.MaximalSelfCentralizing
import Langlands.GroupScheme.Torus.MaximalSplitComparison
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.CentralIsogeny.BaseChange
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof

/-! # Extending a centralizer Weyl action to the reference torus

This file proves `DiagramWeylMoveStatement`. Over the separable closure, a point of the twisted
centralizer normalizing the fixed torus `W` with action `a` normalizes `S = Z_G(W)`; conjugation
by `g₀` moves this to an automorphism `w` of the reference torus `T` commuting with the twist.
`diagramPinnedNormalizer` replaces the normalizing point by a point of the neutral fixed group,
which is lifted to the simply connected derived cover modulo a central point lying in `T`. The
lift normalizes the reference maximal torus of the cover. -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme

universe u

namespace DiagramWeylMoveProof

section General

variable {S : Scheme.{u}}

/-- A monomorphism of underlying schemes over the base is cancellable in group schemes. -/
theorem cancel_mono_grp {X Y Z : GroupScheme S} (s : X ⟶ Y) [Mono s.hom.hom]
    {f g : Z ⟶ X} (h : f ≫ s = g ≫ s) : f = g := by
  apply Grp.hom_ext
  rw [← cancel_mono s.hom.hom, ← Grp.comp_hom_hom, h, Grp.comp_hom_hom]

/-- A point normalizing a torus normalizes the subgroup representing its centralizer. -/
theorem exists_isNormalizingPoint_of_centralizer {U T : CommGroupScheme S} {H : GroupScheme S}
    {j : U.toGrp ⟶ H} {i : T.toGrp ⟶ H} [Mono i.hom.hom.left] {m : Over.mk (𝟙 S) ⟶ H.X}
    {θ : U ≅ U} (hm : IsNormalizingPoint j m θ)
    (hc : torusCentralizer j = SubgroupFunctor.range i) :
    ∃ σ : T ≅ T, IsNormalizingPoint i m σ := by
  have key : ∀ n : normalizerPoints j, ∀ (V : Over S) (x : V ⟶ H.X),
      x ∈ (SubgroupFunctor.range i).carrier V →
      H.constantPoint n V * x * (H.constantPoint n V)⁻¹ ∈
        (SubgroupFunctor.range i).carrier V := by
    intro n V x hx
    have h := torusCentralizer_comap_innerIso_normalizer j n
    rw [hc] at h
    rw [← comp_innerIso_hom, ← SubgroupFunctor.mem_comap, h]
    exact hx
  apply torusNormalizer_le_normalizerPoints i
  intro V a x hx
  rw [comp_eq_constantPoint a m]
  refine ⟨key ⟨m, θ, hm⟩ V x hx, ?_⟩
  have h2 := key (⟨m, θ, hm⟩⁻¹) V x hx
  rwa [Subgroup.coe_inv, constantPoint_inv, inv_inv] at h2

/-- A point of `D` normalizing `a` normalizes, through `i`, the subgroup `s` representing the
centralizer of `w ≫ s = a ≫ i`. -/
theorem exists_isNormalizingPoint_ambient {U T : CommGroupScheme S} {D G : GroupScheme S}
    {a : U.toGrp ⟶ D} {w : U.toGrp ⟶ T.toGrp} {s : T.toGrp ⟶ G} {i : D ⟶ G}
    (hsq : a ≫ i = w ≫ s) (hmono : Mono s.hom.hom)
    (hc : torusCentralizer (w ≫ s) = SubgroupFunctor.range s)
    {x : Over.mk (𝟙 S) ⟶ D.X} {θ : U ≅ U} (hx : IsNormalizingPoint a x θ) :
    ∃ σ : T ≅ T, IsNormalizingPoint s (x ≫ i.hom.hom) σ ∧
      CommGroupScheme.groupHom θ.hom ≫ w = w ≫ CommGroupScheme.groupHom σ.hom := by
  have : Mono s.hom.hom.left := inferInstance
  have h1 : IsNormalizingPoint (w ≫ s) (x ≫ i.hom.hom) θ := by
    unfold IsNormalizingPoint at hx ⊢
    rw [← hsq, Category.assoc, ← innerIso_hom_comp, ← Category.assoc, hx, Category.assoc]
  obtain ⟨σ, hσ⟩ := exists_isNormalizingPoint_of_centralizer h1 hc
  refine ⟨σ, hσ, cancel_mono_grp s ?_⟩
  have h1' : (w ≫ s) ≫ (G.innerIso (x ≫ i.hom.hom)).hom =
      CommGroupScheme.groupHom θ.hom ≫ w ≫ s := h1
  have hσ' : s ≫ (G.innerIso (x ≫ i.hom.hom)).hom = CommGroupScheme.groupHom σ.hom ≫ s := hσ
  rw [Category.assoc, ← h1', Category.assoc, hσ', Category.assoc]

/-- The automorphism induced by a normalizing point fixed by `α` commutes with the
restriction `β` of `α`. -/
theorem groupHom_comm_of_fixed {T : CommGroupScheme S} {G : GroupScheme S}
    {s : T.toGrp ⟶ G} (hmono : Mono s.hom.hom) {n : Over.mk (𝟙 S) ⟶ G.X} {σ : T ≅ T}
    (hn : IsNormalizingPoint s n σ) (α : G ⟶ G) (β : T.toGrp ⟶ T.toGrp)
    (hs : s ≫ α = β ≫ s) (hα : n ≫ α.hom.hom = n) :
    CommGroupScheme.groupHom σ.hom ≫ β = β ≫ CommGroupScheme.groupHom σ.hom := by
  have hn' : s ≫ (G.innerIso n).hom = CommGroupScheme.groupHom σ.hom ≫ s := hn
  have := hmono
  have e1 : (CommGroupScheme.groupHom σ.hom ≫ β) ≫ s = s ≫ (G.innerIso n).hom ≫ α := by
    rw [Category.assoc, ← hs, ← Category.assoc, ← hn', Category.assoc]
  have e2 : (β ≫ CommGroupScheme.groupHom σ.hom) ≫ s = s ≫ (G.innerIso n).hom ≫ α := by
    rw [Category.assoc, ← hn', ← Category.assoc, ← hs, Category.assoc, innerIso_hom_comp, hα]
  exact cancel_mono_grp s (e1.trans e2.symm)

/-- Transport of a normalizing point along a conjugation of tori. -/
theorem isNormalizingPoint_transport {T₁ T₂ : CommGroupScheme S} {G : GroupScheme S}
    {s : T₁.toGrp ⟶ G} {t : T₂.toGrp ⟶ G} {c : T₁ ≅ T₂} {g n : Over.mk (𝟙 S) ⟶ G.X}
    (hc : CommGroupScheme.groupHom c.hom ≫ t = s ≫ (G.innerIso g).hom)
    {σ : T₁ ≅ T₁} (hn : IsNormalizingPoint s n σ) :
    IsNormalizingPoint t (g * n * g⁻¹) (c.symm ≪≫ σ ≪≫ c) := by
  have hn' : s ≫ (G.innerIso n).hom = CommGroupScheme.groupHom σ.hom ≫ s := hn
  have e : CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom c.hom = 𝟙 T₂.toGrp :=
    congrArg CommGroupScheme.groupHom c.inv_hom_id
  have hc' : t ≫ (G.innerIso g⁻¹).hom = CommGroupScheme.groupHom c.inv ≫ s := by
    rw [innerIso_inv_hom, Iso.comp_inv_eq, Category.assoc, ← hc, ← Category.assoc, e,
      Category.id_comp]
  show t ≫ (G.innerIso (g * n * g⁻¹)).hom =
    (CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom σ.hom ≫
      CommGroupScheme.groupHom c.hom) ≫ t
  rw [innerIso_mul_hom, innerIso_mul_hom]
  simp only [← Category.assoc]
  rw [hc']
  simp only [Category.assoc]
  rw [reassoc_of% hn', hc]

/-- Transport of a commutation relation along an isomorphism of tori. -/
theorem groupHom_comm_transport {T₁ T₂ : CommGroupScheme S} (c : T₁ ≅ T₂) (σ : T₁ ≅ T₁)
    (β : T₁.toGrp ⟶ T₁.toGrp) (α : T₂.toGrp ⟶ T₂.toGrp)
    (hβ : CommGroupScheme.groupHom σ.hom ≫ β = β ≫ CommGroupScheme.groupHom σ.hom)
    (hc : β ≫ CommGroupScheme.groupHom c.hom = CommGroupScheme.groupHom c.hom ≫ α) :
    CommGroupScheme.groupHom (c.symm ≪≫ σ ≪≫ c).hom ≫ α =
      α ≫ CommGroupScheme.groupHom (c.symm ≪≫ σ ≪≫ c).hom := by
  have e : CommGroupScheme.groupHom c.hom ≫ CommGroupScheme.groupHom c.inv = 𝟙 T₁.toGrp :=
    congrArg CommGroupScheme.groupHom c.hom_inv_id
  have e' : CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom c.hom = 𝟙 T₂.toGrp :=
    congrArg CommGroupScheme.groupHom c.inv_hom_id
  have hc' : CommGroupScheme.groupHom c.inv ≫ β = α ≫ CommGroupScheme.groupHom c.inv := by
    rw [← Category.comp_id (CommGroupScheme.groupHom c.inv ≫ β), ← e, ← Category.assoc,
      Category.assoc _ β, hc]
    simp only [Category.assoc]
    rw [reassoc_of% e']
  show (CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom σ.hom ≫
      CommGroupScheme.groupHom c.hom) ≫ α =
    α ≫ CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom σ.hom ≫
      CommGroupScheme.groupHom c.hom
  simp only [Category.assoc]
  rw [← hc, reassoc_of% hβ, reassoc_of% hc']

/-- Transport of a compatibility along a subtorus through an isomorphism of tori. -/
theorem restrict_transport {U T₁ T₂ : CommGroupScheme S} (w : U.toGrp ⟶ T₁.toGrp)
    (c : T₁ ≅ T₂) (θ : U ≅ U) (σ : T₁ ≅ T₁)
    (h : CommGroupScheme.groupHom θ.hom ≫ w = w ≫ CommGroupScheme.groupHom σ.hom) :
    CommGroupScheme.groupHom θ.hom ≫ w ≫ CommGroupScheme.groupHom c.hom =
      (w ≫ CommGroupScheme.groupHom c.hom) ≫
        CommGroupScheme.groupHom (c.symm ≪≫ σ ≪≫ c).hom := by
  have e : CommGroupScheme.groupHom c.hom ≫ CommGroupScheme.groupHom c.inv = 𝟙 T₁.toGrp :=
    congrArg CommGroupScheme.groupHom c.hom_inv_id
  show CommGroupScheme.groupHom θ.hom ≫ w ≫ CommGroupScheme.groupHom c.hom =
    (w ≫ CommGroupScheme.groupHom c.hom) ≫ CommGroupScheme.groupHom c.inv ≫
      CommGroupScheme.groupHom σ.hom ≫ CommGroupScheme.groupHom c.hom
  rw [Category.assoc, reassoc_of% e, ← Category.assoc, h, Category.assoc]

/-- Transport of a normalizing point along an identification of tori over the same subgroup. -/
theorem isNormalizingPoint_transport_of_eq {T₁ T₂ : CommGroupScheme S} {G : GroupScheme S}
    {s : T₁.toGrp ⟶ G} {t : T₂.toGrp ⟶ G} {c : T₁ ≅ T₂} {n : Over.mk (𝟙 S) ⟶ G.X}
    (hc : CommGroupScheme.groupHom c.hom ≫ t = s)
    {σ : T₁ ≅ T₁} (hn : IsNormalizingPoint s n σ) :
    IsNormalizingPoint t n (c.symm ≪≫ σ ≪≫ c) := by
  have hn' : s ≫ (G.innerIso n).hom = CommGroupScheme.groupHom σ.hom ≫ s := hn
  have e : CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom c.hom = 𝟙 T₂.toGrp :=
    congrArg CommGroupScheme.groupHom c.inv_hom_id
  have ht : t = CommGroupScheme.groupHom c.inv ≫ s := by
    rw [← hc, reassoc_of% e]
  show t ≫ (G.innerIso n).hom =
    (CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom σ.hom ≫
      CommGroupScheme.groupHom c.hom) ≫ t
  conv_lhs => rw [ht]
  rw [Category.assoc, hn', ← hc]
  simp only [Category.assoc]

/-- Morphisms of commutative group schemes are determined by their underlying group morphisms. -/
theorem groupHom_injective {T₁ T₂ : CommGroupScheme S} {f g : T₁ ⟶ T₂}
    (h : CommGroupScheme.groupHom f = CommGroupScheme.groupHom g) : f = g := h

/-- Two endomorphisms of tori restricting the same endomorphism of the ambient group correspond
under an isomorphism of tori compatible with the inclusions. -/
theorem torus_square_transport {T₁ T₂ : CommGroupScheme S} {G : GroupScheme S}
    (c : T₁ ≅ T₂) (α : T₁.toGrp ⟶ T₁.toGrp) (τ : T₂ ⟶ T₂) (incl : T₂.toGrp ⟶ G)
    (hmono : Mono incl.hom.hom) (t : T₁.toGrp ⟶ G) (θ : G ⟶ G)
    (hc : CommGroupScheme.groupHom c.hom ≫ incl = t)
    (hsq : incl ≫ θ = CommGroupScheme.groupHom τ ≫ incl)
    (hres : t ≫ θ = α ≫ t) :
    α ≫ CommGroupScheme.groupHom c.hom =
      CommGroupScheme.groupHom c.hom ≫ CommGroupScheme.groupHom τ := by
  have := hmono
  apply cancel_mono_grp incl
  rw [Category.assoc, Category.assoc, ← hsq, hc, ← Category.assoc, hc, hres]

/-- Group homomorphisms preserve commuting points. -/
theorem commute_comp {X : Over S} {G H : GroupScheme S} (f : G ⟶ H) {x y : X ⟶ G.X}
    (h : Commute x y) : Commute (x ≫ f.hom.hom) (y ≫ f.hom.hom) := by
  unfold Commute SemiconjBy at *
  rw [← MonObj.mul_comp, ← MonObj.mul_comp, h]

/-- Inner automorphisms of a commutative group scheme are trivial. -/
theorem innerIso_hom_comm (T : CommGroupScheme S) (g : Over.mk (𝟙 S) ⟶ T.toGrp.X) :
    (innerIso T.toGrp g).hom = 𝟙 T.toGrp := by
  apply hom_ext_points
  intro U x
  rw [comp_innerIso_hom, mul_comm (constantPoint T.toGrp g U) x, mul_assoc,
    mul_inv_cancel, mul_one]
  rfl

/-- A point of a commutative subgroup acts trivially on it by conjugation. -/
theorem isNormalizingPoint_of_mem {T : CommGroupScheme S} {G : GroupScheme S}
    (t : T.toGrp ⟶ G) (z : Over.mk (𝟙 S) ⟶ T.toGrp.X) :
    IsNormalizingPoint t (z ≫ t.hom.hom) (Iso.refl T) := by
  show t ≫ (G.innerIso (z ≫ t.hom.hom)).hom = 𝟙 T.toGrp ≫ t
  rw [← innerIso_hom_comp, innerIso_hom_comm]

end General

section Diagram

open GaloisPointComparison CharZeroLocalField

universe v

variable {F : Type u} [Field F]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- Passing from a point with values in the separable closure to the corresponding rational point
of the base change commutes with group morphisms. -/
theorem sec_map {G H : GroupScheme (Spec (CommRingCat.of F))} (φ : G ⟶ H)
    (g : G.affinePoints 𝔸) :
    GeometricLie.sectionOver Ω (G.affinePointsTarget φ 𝔸 g) =
      rationalPoints.map ((𝔹).map φ) (GeometricLie.sectionOver Ω g) := by
  apply (baseChangeCoeffEquiv F Ω H).injective
  rw [DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver, baseChangeCoeffEquiv_map,
    DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver]

/-- The passage to rational points of the base change is multiplicative. -/
theorem sec_mul {G : GroupScheme (Spec (CommRingCat.of F))} (g h : G.affinePoints 𝔸) :
    GeometricLie.sectionOver Ω (g * h) =
      GeometricLie.sectionOver Ω g * GeometricLie.sectionOver Ω h := by
  apply (baseChangeCoeffEquiv F Ω G).injective
  rw [map_mul, DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver,
    DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver,
    DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver]

/-- The passage to rational points of the base change preserves inverses. -/
theorem sec_inv {G : GroupScheme (Spec (CommRingCat.of F))} (g : G.affinePoints 𝔸) :
    GeometricLie.sectionOver Ω g⁻¹ = (GeometricLie.sectionOver Ω g)⁻¹ := by
  apply (baseChangeCoeffEquiv F Ω G).injective
  rw [map_inv, DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver,
    DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver]

/-- A geometric point normalizing a torus through an automorphism normalizes the image of the
geometric points of that torus. -/
theorem range_map_conj {M : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (j : T.toGrp ⟶ M) (x : M.affinePoints 𝔸)
    (σ : (𝕋).obj T ≅ (𝕋).obj T)
    (h : IsNormalizingPoint (T := (𝕋).obj T) ((𝔹).map j) (GeometricLie.sectionOver Ω x) σ) :
    (affinePointsTarget T.toGrp j 𝔸).range.map (MulAut.conj x).toMonoidHom =
      (affinePointsTarget T.toGrp j 𝔸).range := by
  have hc : GeometricLie.ConjugatesTori Ω j j x σ := by
    unfold GeometricLie.ConjugatesTori
    exact h.symm
  have hinv : GeometricLie.ConjugatesTori Ω j j x⁻¹ σ.symm := by
    unfold GeometricLie.ConjugatesTori
    rw [sec_inv]
    exact h.inv.symm
  apply le_antisymm
  · rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, DiagramTorsionCoordinate.conjugatesTori_apply hc z⟩
  · rintro _ ⟨z, rfl⟩
    have e := DiagramTorsionCoordinate.conjugatesTori_apply hinv z
    refine Subgroup.mem_map.2 ⟨x⁻¹ * affinePointsTarget T.toGrp j 𝔸 z * x⁻¹⁻¹, ⟨_, e⟩, ?_⟩
    show x * (x⁻¹ * affinePointsTarget T.toGrp j 𝔸 z * x⁻¹⁻¹) * x⁻¹ = _
    group

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

variable {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

set_option maxHeartbeats 1000000 in
/-- A centralizer point normalizing the fixed torus normalizes `S`, compatibly with the
inclusion of the fixed torus and with the restriction of `θ` to `S`. -/
theorem exists_action_S (Q : DiagramUnramified O ε) (x : Q.point.twist.D.affinePoints 𝔸)
    (a : (𝕋).obj Q.torus.W ≅ (𝕋).obj Q.torus.W) (hx : Q.normalizesFixed x a) :
    ∃ σ : (𝕋).obj Q.pair.S ≅ (𝕋).obj Q.pair.S,
      IsNormalizingPoint (T := (𝕋).obj Q.pair.S) ((𝔹).map Q.pair.s)
        (GeometricLie.sectionOver Ω
          (Q.point.twist.D.affinePointsTarget Q.point.twist.i 𝔸 x)) σ ∧
      CommGroupScheme.groupHom a.hom ≫ (𝔹).map Q.torus.w =
        (𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom σ.hom ∧
      CommGroupScheme.groupHom σ.hom ≫ (𝔹).map Q.pair.β.asIso.hom =
        (𝔹).map Q.pair.β.asIso.hom ≫ CommGroupScheme.groupHom σ.hom := by
  have hrep := Q.torus.centralizer.baseChange (algebraBaseMap F Ω)
  have hmono : Mono ((𝔹).map Q.pair.s).hom.hom := hrep.1
  have hc0 : torusCentralizer (T := (𝕋).obj Q.torus.W)
      ((𝔹).map (Q.torus.w ≫ Q.pair.s)) = SubgroupFunctor.range ((𝔹).map Q.pair.s) := by
    rw [torusCentralizer_baseChange, hrep.2]
  have hc : torusCentralizer (T := (𝕋).obj Q.torus.W)
      ((𝔹).map Q.torus.w ≫ (𝔹).map Q.pair.s) = SubgroupFunctor.range ((𝔹).map Q.pair.s) := by
    rw [← hc0, Functor.map_comp]
    rfl
  have hsq : (𝔹).map Q.torus.a ≫ (𝔹).map Q.point.twist.i =
      (𝔹).map Q.torus.w ≫ (𝔹).map Q.pair.s := by
    rw [← Functor.map_comp, ← Functor.map_comp, Q.torus.square]
  have hx' : IsNormalizingPoint (T := (𝕋).obj Q.torus.W) ((𝔹).map Q.torus.a)
      (GeometricLie.sectionOver Ω x) a := hx.symm
  obtain ⟨σ, hσ, hcomm⟩ := exists_isNormalizingPoint_ambient (U := (𝕋).obj Q.torus.W)
    (T := (𝕋).obj Q.pair.S) hsq hmono hc hx'
  have hn : GeometricLie.sectionOver Ω x ≫ ((𝔹).map Q.point.twist.i).hom.hom =
      GeometricLie.sectionOver Ω (Q.point.twist.D.affinePointsTarget Q.point.twist.i 𝔸 x) :=
    (sec_map _ _).symm
  rw [hn] at hσ
  refine ⟨σ, hσ, hcomm, ?_⟩
  have hr : (𝔹).map Q.pair.s ≫ (𝔹).map Q.point.twist.α.asIso.hom =
      (𝔹).map Q.pair.β.asIso.hom ≫ (𝔹).map Q.pair.s := by
    rw [← Functor.map_comp, ← Functor.map_comp, Q.point.restrict]
  refine groupHom_comm_of_fixed hmono hσ ((𝔹).map Q.point.twist.α.asIso.hom) _ ?_ ?_
  · exact hr
  · rw [← hn, Category.assoc, ← Grp.comp_hom_hom, ← Functor.map_comp,
      Q.point.twist.neutral.comp_eq]

/-- The action on `S` transported to the reference torus `T` by the conjugation `c`. -/
theorem exists_action_T (Q : DiagramUnramified O ε) (x : Q.point.twist.D.affinePoints 𝔸)
    (a : (𝕋).obj Q.torus.W ≅ (𝕋).obj Q.torus.W) (hx : Q.normalizesFixed x a) :
    ∃ w : (𝕋).obj D.T ≅ (𝕋).obj D.T,
      GeometricLie.ConjugatesTori Ω D.t D.t (Q.inReference x) w ∧
      CommGroupScheme.groupHom a.hom ≫ Q.referenceFixed =
        Q.referenceFixed ≫ CommGroupScheme.groupHom w.hom ∧
      CommGroupScheme.groupHom w.hom ≫ (𝔹).map D.α.asIso.hom =
        (𝔹).map D.α.asIso.hom ≫ CommGroupScheme.groupHom w.hom := by
  obtain ⟨σ, hσ, hcomm, hβ⟩ := exists_action_S Q x a hx
  have hconj : CommGroupScheme.groupHom Q.pair.c.hom ≫ (𝔹).map D.t =
      (𝔹).map Q.pair.s ≫ (((𝔹).obj D.G).innerIso (GeometricLie.sectionOver Ω
        (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 Q.pair.g₀))).hom := Q.pair.conjG
  have ht := isNormalizingPoint_transport (T₁ := (𝕋).obj Q.pair.S) (T₂ := (𝕋).obj D.T)
    hconj hσ
  refine ⟨Q.pair.c.symm ≪≫ σ ≪≫ Q.pair.c, ?_, ?_, ?_⟩
  · have e : GeometricLie.sectionOver Ω (Q.inReference x) =
        GeometricLie.sectionOver Ω (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 Q.pair.g₀) *
          GeometricLie.sectionOver Ω (Q.point.twist.D.affinePointsTarget Q.point.twist.i 𝔸 x) *
          (GeometricLie.sectionOver Ω
            (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 Q.pair.g₀))⁻¹ := by
      rw [DiagramUnramified.inReference, MulAut.conj_apply, sec_mul, sec_mul, sec_inv]
    unfold GeometricLie.ConjugatesTori
    rw [e]
    exact ht.symm
  · exact restrict_transport (U := (𝕋).obj Q.torus.W) (T₁ := (𝕋).obj Q.pair.S)
      (T₂ := (𝕋).obj D.T) _ Q.pair.c a σ hcomm
  · exact groupHom_comm_transport Q.pair.c σ _ _ hβ Q.intertwine

/-- The pinned normalizer statement over the separable closure: a normalizing point of `T`
whose action commutes with the twist can be replaced by a point of the neutral fixed group. -/
theorem exists_fixed_normalizing (hpn : DiagramPinnedNormalizerStatement.{u})
    (htame : DiagramTorsion (residueChar F) D.θ) (hP : D.HasPinning)
    (w : (𝕋).obj D.T ≅ (𝕋).obj D.T) (n : rationalPoints ((𝔹).obj D.G))
    (hn : IsNormalizingPoint (T := (𝕋).obj D.T) ((𝔹).map D.t) n w)
    (hα : CommGroupScheme.groupHom w.hom ≫ (𝔹).map D.α.asIso.hom =
      (𝔹).map D.α.asIso.hom ≫ CommGroupScheme.groupHom w.hom) :
    ∃ y : rationalPoints ((𝔹).obj D.fixed),
      IsNormalizingPoint (T := (𝕋).obj D.T) ((𝔹).map D.t)
        (rationalPoints.map ((𝔹).map D.incl) y) w := by
  have : IsAffineHom D.G.X.hom := D.redG.isAffineHom
  have : IsAffineHom ((𝔹).obj D.G).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd D.G.X.hom (algebraBaseMap F Ω)))
  obtain ⟨p, θ, c, hθ, hc⟩ := hP
  obtain ⟨m, hm, -, hpow⟩ := htame
  have hauto : (⟨θ.groupIso⟩ : Aut ((𝔹).obj D.G)) = (𝔹).mapAut D.G D.θ := by
    rw [hθ]
    rfl
  have hpow' : (⟨θ.groupIso⟩ : Aut ((𝔹).obj D.G)) ^ m = 1 := by
    rw [hauto, ← map_pow, hpow, map_one]
  have hfix : IsConnectedFixed ⟨θ.groupIso⟩ ((𝔹).map D.incl) := by
    rw [hauto]
    exact D.neutral.baseChange _
  have hnp : IsNormalizingPoint p.inclusion n (c.symm ≪≫ w ≪≫ c) :=
    isNormalizingPoint_transport_of_eq hc hn
  -- the twist on `p.torus` corresponds to `D.α` on `T`
  have hmono : Mono p.inclusion.hom.hom := by
    have : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
    exact Over.mono_of_mono_left _
  have hgi : θ.groupIso.hom = (𝔹).map D.θ.asIso.hom := by rw [hθ]; rfl
  have hres : (𝔹).map D.t ≫ (𝔹).map D.θ.asIso.hom =
      (𝔹).map D.α.asIso.hom ≫ (𝔹).map D.t := by
    rw [← Functor.map_comp, ← Functor.map_comp, D.restrict]
  have hτ : (𝔹).map D.α.asIso.hom ≫ CommGroupScheme.groupHom c.hom =
      CommGroupScheme.groupHom c.hom ≫ CommGroupScheme.groupHom θ.torusIso.hom :=
    torus_square_transport (T₁ := (𝕋).obj D.T) c _ θ.torusIso.hom p.inclusion hmono _ _ hc
      (hgi ▸ θ.square) hres
  have hcomm := groupHom_comm_transport c w _ _ hα hτ
  have hcomm' : (c.symm ≪≫ w ≪≫ c).hom ≫ θ.torusIso.hom =
      θ.torusIso.hom ≫ (c.symm ≪≫ w ≪≫ c).hom := groupHom_injective hcomm
  obtain ⟨y, hy⟩ := (hpn p θ m hm hpow' ((𝔹).map D.incl) hfix (c.symm ≪≫ w ≪≫ c)).1
    ⟨⟨n, hnp⟩, hcomm'⟩
  refine ⟨y, ?_⟩
  have hback := isNormalizingPoint_transport_of_eq (c := c.symm) (t := (𝔹).map D.t)
    (by
      have e : CommGroupScheme.groupHom c.inv ≫ CommGroupScheme.groupHom c.hom = 𝟙 _ :=
        congrArg CommGroupScheme.groupHom c.inv_hom_id
      show CommGroupScheme.groupHom c.inv ≫ (𝔹).map D.t = p.inclusion
      rw [← hc, reassoc_of% e]) hy
  have hw : (c.symm.symm ≪≫ (c.symm ≪≫ w ≪≫ c) ≪≫ c.symm) = w := by
    ext1
    simp
  rwa [hw] at hback

/-- A geometric point of the centre of the neutral fixed group lies in the reference torus: it
centralizes the fixed torus, hence lies in `S`, and it commutes with `g₀`, which conjugates `S`
onto `T`. -/
theorem exists_torus_of_center (Q : DiagramUnramified O ε) (z : D.fixed.affinePoints 𝔸)
    (hz : z ∈ (center D.fixed).carrier _) :
    ∃ zT : affinePoints D.T.toGrp 𝔸,
      affinePointsTarget D.T.toGrp D.t 𝔸 zT = D.fixed.affinePointsTarget D.incl 𝔸 z := by
  have hW : ConnectedSpace Q.torus.W.toGrp.X.left :=
    (IsTorus.isConnectedReductive_of_fieldSplitting Q.torus.maximal.1).connectedSpace
  have hg : (Q.torus.w ≫ Q.pair.s) ≫ D.θ.asIso.hom = Q.torus.w ≫ Q.pair.s := by
    rw [Category.assoc, Q.pair.restrict, ← Category.assoc, Q.torus.fixed.comp_eq]
  obtain ⟨w', hw'⟩ := FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed D.neutral _ hg
  have hcent : D.fixed.affinePointsTarget D.incl 𝔸 z ∈
      (torusCentralizer (Q.torus.w ≫ Q.pair.s)).carrier _ := by
    intro V a t
    rw [← hw', affinePointsTarget_apply, Grp.comp_hom_hom]
    simpa only [Category.assoc] using commute_comp D.incl (hz V a (t ≫ w'.hom.hom))
  rw [← Q.torus.centralizer.2, SubgroupFunctor.mem_range] at hcent
  obtain ⟨zS, hzS⟩ := hcent
  have hcomm := commute_comp D.incl (hz _ (𝟙 _) (Q.pair.g₀ ≫ (D.p ≫ D.i).hom.hom))
  refine ⟨diagramExtensionPoints (G := Q.pair.S.toGrp) (H := D.T.toGrp)
    (CommGroupScheme.groupHom Q.pair.c.hom) zS, ?_⟩
  rw [DiagramTorsionCoordinate.conjugatesTori_apply Q.pair.conjG zS]
  have e1 : affinePointsTarget _ Q.pair.s 𝔸 zS = D.fixed.affinePointsTarget D.incl 𝔸 z := hzS
  have e2 : Commute (D.fixed.affinePointsTarget D.incl 𝔸 z)
      (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 Q.pair.g₀) := by
    simpa only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc,
      Category.id_comp] using hcomm
  rw [e1, ← e2.eq, mul_inv_cancel_right]

/-- A geometric point of the neutral fixed group normalizing `T` can be replaced by the image of a
geometric point of the simply connected cover inducing the same automorphism of `T`. -/
theorem exists_cover_normalizing (Q : DiagramUnramified O ε) (w : (𝕋).obj D.T ≅ (𝕋).obj D.T)
    (y : rationalPoints ((𝔹).obj D.fixed))
    (hy : IsNormalizingPoint (T := (𝕋).obj D.T) ((𝔹).map D.t)
      (rationalPoints.map ((𝔹).map D.incl) y) w) :
    ∃ x : D.C.affinePoints 𝔸, IsNormalizingPoint (T := (𝕋).obj D.T) ((𝔹).map D.t)
      (GeometricLie.sectionOver Ω (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x)) w := by
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField _
  obtain ⟨g, rfl⟩ : ∃ g : D.fixed.affinePoints 𝔸, y = GeometricLie.sectionOver Ω g := by
    refine ⟨baseChangeCoeffEquiv F Ω D.fixed y, ?_⟩
    apply (baseChangeCoeffEquiv F Ω D.fixed).injective
    rw [DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver]
  obtain ⟨x, z, hz, hgz⟩ := D.cover.exists_central_mul_lift (K := Ω) g
  obtain ⟨zT, hzT⟩ := exists_torus_of_center Q z hz
  refine ⟨x, ?_⟩
  have e : D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x =
      (affinePointsTarget D.T.toGrp D.t 𝔸 zT)⁻¹ * D.fixed.affinePointsTarget D.incl 𝔸 g := by
    rw [hzT, hgz, map_mul, inv_mul_cancel_left]
    simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  have h1 : IsNormalizingPoint (T := (𝕋).obj D.T) ((𝔹).map D.t)
      (GeometricLie.sectionOver Ω (affinePointsTarget D.T.toGrp D.t 𝔸 zT)) (Iso.refl _) := by
    rw [sec_map]
    exact isNormalizingPoint_of_mem (T := (𝕋).obj D.T) _ _
  have h2 : IsNormalizingPoint (T := (𝕋).obj D.T) ((𝔹).map D.t)
      (GeometricLie.sectionOver Ω (D.fixed.affinePointsTarget D.incl 𝔸 g)) w := by
    rw [sec_map]
    exact hy
  have h3 := h1.inv.mul h2
  rw [e, sec_mul, sec_inv]
  simpa only [Iso.refl_symm, Iso.trans_refl] using h3

/-- The reference maximal torus of the cover maps into the reference torus of `G` after
extension of scalars to the separable closure. -/
theorem exists_torus_factor :
    ∃ tR : (𝕋).obj D.R ⟶ (𝕋).obj D.T,
      (𝔹).map D.r ≫ (𝔹).map D.p ≫ (𝔹).map (D.i ≫ D.incl) =
        CommGroupScheme.groupHom tR ≫ (𝔹).map D.t := by
  have hj : IsClosedSubgroup ((𝔹).map D.t) :=
    IsClosedSubgroup.baseChange (algebraBaseMap F Ω) D.maxT.2.1
  have : IsClosedImmersion ((𝔹).map D.t).hom.hom.left := hj
  have hrep : (SubgroupFunctor.range ((𝔹).map D.t)).IsRepresentedBy ((𝔹).map D.t) :=
    ⟨Over.mono_of_mono_left _, rfl⟩
  have hT : IsTorus ((𝕋).obj D.R).toGrp := IsTorus.baseChange (K := Ω) D.maxR.1
  have : Smooth ((𝔹).obj D.R.toGrp).X.hom :=
    (IsTorus.isConnectedReductive_of_fieldSplitting hT).smooth
  have : IsReduced ((𝔹).obj D.R.toGrp).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field Ω _
      ((𝔹).obj D.R.toGrp).X.hom
  have hle : SubgroupFunctor.range ((𝔹).map (D.r ≫ D.p ≫ D.i ≫ D.incl)) ≤
      SubgroupFunctor.range ((𝔹).map D.t) := by
    refine SubgroupFunctor.range_le_of_dense_rationalPoints
      (AlgebraicGeometry.PointTopology.hasDenseRationalPoints_of_smooth_of_isSepClosed Ω _) hj ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨zA, rfl⟩ : ∃ zA : affinePoints D.R.toGrp 𝔸, z = GeometricLie.sectionOver Ω zA := by
      refine ⟨baseChangeCoeffEquiv F Ω D.R.toGrp z, ?_⟩
      apply (baseChangeCoeffEquiv F Ω D.R.toGrp).injective
      rw [DiagramTorsionCoordinate.baseChangeCoeffEquiv_sectionOver]
    obtain ⟨zT, hzT⟩ := D.weyl.torus ⟨affinePointsTarget D.R.toGrp D.r 𝔸 zA, ⟨zA, rfl⟩, rfl⟩
    refine ⟨GeometricLie.sectionOver Ω zT, ?_⟩
    have e1 := sec_map D.t zT
    have e2 := sec_map (D.r ≫ D.p ≫ D.i ≫ D.incl) zA
    have e3 : D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸
        (affinePointsTarget D.R.toGrp D.r 𝔸 zA) =
        affinePointsTarget D.R.toGrp (D.r ≫ D.p ≫ D.i ≫ D.incl) 𝔸 zA := by
      simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
    rw [hzT, e3, e2] at e1
    exact e1.symm
  refine ⟨Additive.ofMul (hrep.liftOfLE _ hle), ?_⟩
  refine Eq.trans ?_ (hrep.liftOfLE_comp _ hle).symm
  simp only [Functor.map_comp]

/-- A geometric point of the cover whose image normalizes `T` normalizes the geometric points of
the reference maximal torus `R` of the cover. -/
theorem cover_normalizes (x : D.C.affinePoints 𝔸) (w : (𝕋).obj D.T ≅ (𝕋).obj D.T)
    (hx : IsNormalizingPoint (T := (𝕋).obj D.T) ((𝔹).map D.t)
      (GeometricLie.sectionOver Ω (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 x)) w) :
    (affinePointsTarget D.R.toGrp D.r 𝔸).range.map (MulAut.conj x).toMonoidHom =
      (affinePointsTarget D.R.toGrp D.r 𝔸).range := by
  have hC : IsConnectedReductive D.C :=
    D.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom D.C.X.hom := hC.isAffineHom
  have : IsAffineHom ((𝔹).obj D.C).X.hom :=
    inferInstanceAs (IsAffineHom (Limits.pullback.snd D.C.X.hom (algebraBaseMap F Ω)))
  have hdi : IsClosedSubgroup ((𝔹).map D.i) :=
    IsClosedSubgroup.baseChange (algebraBaseMap F Ω) D.cover.isDerivedSubgroup.1
  have : IsClosedImmersion ((𝔹).map D.i).hom.hom.left := hdi
  have : Mono ((𝔹).map D.incl).hom.hom := (D.neutral.baseChange (algebraBaseMap F Ω)).mono_hom
  have : Mono ((𝔹).map (D.i ≫ D.incl)).hom.hom.left := by
    rw [Functor.map_comp, Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have hπ : IsCentralIsogeny ((𝔹).map D.p) :=
    D.cover.isSimplyConnectedCover.isCentralIsogeny.baseChange (algebraBaseMap F Ω)
  have hmax : IsMaximalTorus (T := (𝕋).obj D.R) ((𝔹).map D.r) :=
    isMaximalTorus_baseChange_of_torusCentralizer_eq Ω D.maxR.1 D.maxR.2.1
      (maximalTorusCentralizer F D.C hC D.R D.r D.maxR)
  have hi : IsMaximalSplitTorus (T := (𝕋).obj D.R) ((𝔹).map D.r) :=
    hmax.isMaximalSplitTorus (toriAreSplit_of_isSepClosed Ω _ hmax.1)
  obtain ⟨tR, htR⟩ := exists_torus_factor (D := D)
  have hc : rationalPoints.map ((𝔹).map D.p ≫ (𝔹).map (D.i ≫ D.incl))
      (GeometricLie.sectionOver Ω x) ∈ normalizerPoints (T := (𝕋).obj D.T) ((𝔹).map D.t) := by
    rw [← Functor.map_comp, ← sec_map]
    exact ⟨w, hx⟩
  obtain ⟨σ, hσ⟩ := DerivedCoverNormalizerLift.mem_normalizerPoints (T := (𝕋).obj D.R)
    (S := (𝕋).obj D.T) ((𝔹).map D.p) ((𝔹).map (D.i ≫ D.incl)) hπ ((𝔹).map D.r) hi
    ((𝔹).map D.t) tR htR _ hc
  exact range_map_conj D.r x σ hσ

end Diagram

/-- The Weyl move, given the pinned normalizer statement. -/
theorem diagramWeylMove_of_pinnedNormalizer (hpn : DiagramPinnedNormalizerStatement.{u}) :
    DiagramWeylMoveStatement.{u, v} := by
  intro F _ _ _ _ _ D Z X B O ε Q hP K T x a b hx hb
  obtain ⟨w, hconj, hres, hα⟩ := exists_action_T Q x a hx
  have hn : IsNormalizingPoint (T := (CommGroupScheme.baseChange
      (algebraBaseMap F (SeparableClosure F))).obj D.T)
      ((GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map D.t)
      (GeometricLie.sectionOver (SeparableClosure F) (Q.inReference x)) w := by
    unfold GeometricLie.ConjugatesTori at hconj
    exact hconj.symm
  obtain ⟨y, hy⟩ := exists_fixed_normalizing hpn O.tame hP w _ hn hα
  obtain ⟨c, hc⟩ := exists_cover_normalizing Q w y hy
  refine ⟨⟨w, a, b, ⟨c, cover_normalizes c w hc, ?_⟩, ⟨x, hx⟩, hb, hres⟩, rfl, rfl, hconj⟩
  unfold GeometricLie.ConjugatesTori
  exact hc.symm

end DiagramWeylMoveProof

/-- Every centralizer Weyl action over the base field extends to a Weyl move of the reference
torus of the diagram. -/
theorem diagramWeylMove : DiagramWeylMoveStatement.{u, v} :=
  DiagramWeylMoveProof.diagramWeylMove_of_pinnedNormalizer diagramPinnedNormalizer

end Langlands.Endoscopy.Weighted
