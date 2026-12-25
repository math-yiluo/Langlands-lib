import Langlands.Endoscopy.Weighted.DiagramGeometricClass
import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent
import Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof
import Langlands.Endoscopy.Weighted.HenselianFixedCosetReduction
import Langlands.Geometry.Building.TwistedFixedTranslationCentralizer
import Langlands.GroupScheme.Reductive.TitsKernelIndexData
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.TorusNormalizer

/-! # The single geometric class specified by a regular torus equation: proof -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison

universe u v

namespace DiagramGeometricClassProof

/-! ### Points over an extension field -/

section Points

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- On `K`-points, composing a rational point of `G_K` with `f` is `diagramExtensionPoints f`. -/
theorem basePoints_comp {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ⟶ baseChanged F K H)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X) :
    TransferFactor.basePoints F K H (x ≫ f.hom.hom) =
      diagramExtensionPoints f (TransferFactor.basePoints F K G x) := by
  rw [TransferFactor.basePoints_eq_baseChangeCoeffEquiv',
    TransferFactor.basePoints_eq_baseChangeCoeffEquiv']
  change _ = baseChangeCoeffEquiv F K H (rationalPoints.map f
    ((baseChangeCoeffEquiv F K G).symm (baseChangeCoeffEquiv F K G x)))
  rw [MulEquiv.symm_apply_apply, rationalPoints.map_apply]

/-- `diagramExtensionPoints f` composes the corresponding rational point of `G_K` with `f`. -/
theorem diagramExtensionPoints_apply {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ⟶ baseChanged F K H) (x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints f x =
      TransferFactor.basePoints F K H ((TransferFactor.basePoints F K G).symm x ≫ f.hom.hom) := by
  rw [basePoints_comp, MulEquiv.apply_symm_apply]

/-- `diagramExtensionPoints` is functorial: composition. -/
theorem diagramExtensionPoints_comp {G H J : GroupScheme (Spec (CommRingCat.of F))}
    (f : baseChanged F K G ⟶ baseChanged F K H) (g : baseChanged F K H ⟶ baseChanged F K J)
    (x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints (f ≫ g) x = diagramExtensionPoints g (diagramExtensionPoints f x) := by
  rw [diagramExtensionPoints_apply (f ≫ g), diagramExtensionPoints_apply f,
    diagramExtensionPoints_apply g, MulEquiv.symm_apply_apply, Grp.comp_hom_hom, Category.assoc]

/-- `diagramExtensionPoints` is functorial: identities. -/
theorem diagramExtensionPoints_id (G : GroupScheme (Spec (CommRingCat.of F)))
    (x : G.affinePoints (CommAlgCat.of F K)) :
    diagramExtensionPoints (𝟙 (baseChanged F K G)) x = x := by
  rw [diagramExtensionPoints_apply, Grp.id_hom_hom, Category.comp_id, MulEquiv.apply_symm_apply]

/-- On `K`-points, the base change of a homomorphism acts as the homomorphism itself. -/
theorem affinePointsTarget_eq_diagramExtensionPoints {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (x : G.affinePoints (CommAlgCat.of F K)) :
    G.affinePointsTarget f (CommAlgCat.of F K) x =
      diagramExtensionPoints (G := G) (H := H)
        ((GroupScheme.baseChange (algebraBaseMap F K)).map f) x := by
  rw [diagramExtensionPoints_apply]
  refine Eq.trans ?_ (TransferFactor.basePoints_comp_baseChange f _).symm
  rw [MulEquiv.apply_symm_apply]

/-- The inverse of an isomorphism of base-changed tori undoes it on `K`-points. -/
theorem diagramExtensionPoints_inv_hom {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj U)
    (x : affinePoints T.toGrp (CommAlgCat.of F K)) :
    diagramExtensionPoints (G := U.toGrp) (H := T.toGrp) (CommGroupScheme.groupHom c.inv)
      (diagramExtensionPoints (G := T.toGrp) (H := U.toGrp) (CommGroupScheme.groupHom c.hom) x) =
        x := by
  rw [← diagramExtensionPoints_comp]
  have e : CommGroupScheme.groupHom c.hom ≫ CommGroupScheme.groupHom c.inv =
      𝟙 (baseChanged F K T.toGrp) :=
    congrArg Additive.toMul c.hom_inv_id
  rw [e, diagramExtensionPoints_id]

/-- The section over `K` given by the coefficient comparison is `sectionOver`. -/
theorem baseChangeCoeffEquiv_symm_eq_sectionOver (M : GroupScheme (Spec (CommRingCat.of F)))
    (g : M.affinePoints (CommAlgCat.of F K)) :
    (baseChangeCoeffEquiv F K M).symm g = GeometricLie.sectionOver K g := by
  apply (baseChangeCoeffEquiv F K M).injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [baseChangeCoeffEquiv_left, GeometricLie.sectionOver,
    AffineWeil.sectionsCoeffEquiv_symm_left]
  exact (congrArg (fun p => p.left)
    ((Lie.affineBaseChangeEquiv F K M K).apply_symm_apply g)).symm.trans
    (Lie.affineBaseChangeEquiv_left F K M K _)

/-- The rational point of `G_K` attached to a `K`-point by `basePoints` is `sectionOver`. -/
theorem basePoints_symm_eq_sectionOver (M : GroupScheme (Spec (CommRingCat.of F)))
    (g : M.affinePoints (CommAlgCat.of F K)) :
    (TransferFactor.basePoints F K M).symm g = GeometricLie.sectionOver K g := by
  apply (TransferFactor.basePoints F K M).injective
  rw [MulEquiv.apply_symm_apply, TransferFactor.basePoints_eq_baseChangeCoeffEquiv',
    ← baseChangeCoeffEquiv_symm_eq_sectionOver, MulEquiv.apply_symm_apply]

/-- On `K`-points, an isomorphism of tori induced by conjugation by `g` is conjugation by `g`. -/
theorem conjugatesTori_points {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {s : S.toGrp ⟶ G} {t : T.toGrp ⟶ G}
    {g : G.affinePoints (CommAlgCat.of F K)}
    {c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    (hc : GeometricLie.ConjugatesTori K s t g c) (a : affinePoints S.toGrp (CommAlgCat.of F K)) :
    affinePointsTarget T.toGrp t (CommAlgCat.of F K)
        (diagramExtensionPoints (G := S.toGrp) (H := T.toGrp) (CommGroupScheme.groupHom c.hom) a) =
      g * affinePointsTarget S.toGrp s (CommAlgCat.of F K) a * g⁻¹ := by
  have key : (CommGroupScheme.groupHom c.hom).hom.hom ≫
      ((GroupScheme.baseChange (algebraBaseMap F K)).map t).hom.hom =
      ((GroupScheme.baseChange (algebraBaseMap F K)).map s).hom.hom ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj G).innerIso
          ((TransferFactor.basePoints F K G).symm g)).hom.hom.hom := by
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, basePoints_symm_eq_sectionOver]
    exact congrArg (fun f => f.hom.hom) hc
  have h1 := TransferFactor.basePoints_comp_baseChange_innerIso s g
    ((TransferFactor.basePoints F K S.toGrp).symm a)
  rw [Grp.comp_hom_hom, ← key, ← Category.assoc, TransferFactor.basePoints_comp_baseChange,
    MulEquiv.apply_symm_apply] at h1
  rw [diagramExtensionPoints_apply]
  exact h1

/-- A closed subgroup is injective on `K`-points. -/
theorem affinePointsTarget_injective {H G : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ G)
    (hf : IsClosedSubgroup f) :
    Function.Injective (H.affinePointsTarget f (CommAlgCat.of F K)) := by
  have : IsClosedImmersion f.hom.hom.left := hf
  have : Mono f.hom.hom := Over.mono_of_mono_left _
  exact fun x y h => (cancel_mono f.hom.hom).mp h

/-- Composition of homomorphisms acts on `K`-points by composition. -/
theorem affinePointsTarget_comp {A B C : GroupScheme (Spec (CommRingCat.of F))} (f : A ⟶ B)
    (g : B ⟶ C) (p : A.affinePoints (CommAlgCat.of F K)) :
    A.affinePointsTarget (f ≫ g) (CommAlgCat.of F K) p =
      B.affinePointsTarget g (CommAlgCat.of F K) (A.affinePointsTarget f (CommAlgCat.of F K) p) := by
  simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]

/-- Points of a commutative group scheme commute. -/
theorem points_mul_comm (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (a b : affinePoints T.toGrp (CommAlgCat.of F K)) : a * b = b * a :=
  ((isCommMonObj_iff_isMulCommutative T.toGrp.X).mp inferInstance _).is_comm.comm a b

end Points

/-! ### Self-centralizing maximal tori on separable-closure points -/

section Centralizer

variable {k : Type u} [Field k]

/-- A separable-closure point commuting with all points of a maximal torus lies in the torus. -/
theorem mem_range_of_commute [Infinite (SeparableClosure k)]
    {H : GroupScheme (Spec (CommRingCat.of k))} (redH : IsConnectedReductive H)
    {U : CommGroupScheme (Spec (CommRingCat.of k))} (u : U.toGrp ⟶ H) (hu : IsMaximalTorus u)
    (x : H.affinePoints (CommAlgCat.of k (SeparableClosure k)))
    (hx : ∀ z, x * affinePointsTarget U.toGrp u (CommAlgCat.of k (SeparableClosure k)) z =
      affinePointsTarget U.toGrp u (CommAlgCat.of k (SeparableClosure k)) z * x) :
    x ∈ (affinePointsTarget U.toGrp u (CommAlgCat.of k (SeparableClosure k))).range := by
  have : IsAffineHom H.X.hom := redH.isAffineHom
  set y := (TransferFactor.basePoints k (SeparableClosure k) H).symm x with hy
  have hcomm : ∀ s : rationalPoints (baseChanged k (SeparableClosure k) U.toGrp),
      Commute y (rationalPoints.map
        ((GroupScheme.baseChange (baseMap k (SeparableClosure k))).map u) s) := by
    intro s
    apply (TransferFactor.basePoints k (SeparableClosure k) H).injective
    rw [map_mul, map_mul, rationalPoints.map_apply]
    rw [TransferFactor.basePoints_comp_baseChange, hy, MulEquiv.apply_symm_apply]
    exact hx _
  have h1 :=
    Langlands.Geometry.Building.TwistedFixedTranslationCentralizer.comp_innerIso_eq_of_commute u
      (isSplitTorus_baseChange_separableClosure hu.1) y hcomm
  have h2 : y ∈ centralizerPoints
      (T := (CommGroupScheme.baseChange (algebraBaseMap k (SeparableClosure k))).obj U)
      ((GroupScheme.baseChange (algebraBaseMap k (SeparableClosure k))).map u) :=
    (mem_centralizerPoints _).mpr h1
  have h3 := centralizerPoints_le_torusCentralizer _ h2
  rw [torusCentralizer_baseChange, maximalTorusCentralizer k H redH U u hu,
    ← SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.mem_range] at h3
  obtain ⟨z, hz⟩ := h3
  refine ⟨TransferFactor.basePoints k (SeparableClosure k) U.toGrp z, ?_⟩
  rw [← TransferFactor.basePoints_comp_baseChange, hz, hy, MulEquiv.apply_symm_apply]

/-- In characteristic zero the separable closure is infinite. -/
theorem infinite_separableClosure [CharZero k] : Infinite (SeparableClosure k) :=
  haveI : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  Infinite.of_injective (algebraMap k (SeparableClosure k)) (algebraMap k _).injective

end Centralizer

/-! ### The orbit argument on abstract groups -/

section Abstract

variable {G H T U C : Type*} [Group G] [Group H] [Group T] [Group U] [Group C] {X : Type*}

/-- Conjugation by `1` is the identity. -/
theorem conj_one (B : TwistedSpace G X) (p : X) : B.conj 1 p = p := by
  rw [TwistedSpace.conj, inv_one, B.one_left, B.right_one]

/-- Conjugation by `x⁻¹` undoes conjugation by `x`. -/
theorem conj_inv_conj (B : TwistedSpace G X) (x : G) (p : X) : B.conj x⁻¹ (B.conj x p) = p := by
  rw [← TwistedSpace.conj_mul, mul_inv_cancel, conj_one]

/-- Conjugation by `x` undoes conjugation by `x⁻¹`. -/
theorem conj_conj_inv (B : TwistedSpace G X) (x : G) (p : X) : B.conj x (B.conj x⁻¹ p) = p := by
  rw [← TwistedSpace.conj_mul, inv_mul_cancel, conj_one]

/-- Conjugation in the coordinate at a point `δ` with `δ g = θ(g) δ`. -/
theorem conj_left (B : TwistedSpace G X) {δ : X} {θ : G →* G}
    (hθ : ∀ g, B.right δ g = B.left (θ g) δ) (x g : G) :
    B.conj x (B.left g δ) = B.left (x⁻¹ * g * θ x) δ := by
  rw [TwistedSpace.conj, B.mul_left, B.mul_left, B.commute, B.commute, hθ]

/-- Left translation of a conjugate. -/
theorem left_conj (B : TwistedSpace G X) (x g : G) (p : X) :
    B.left x (B.conj g p) = B.conj g (B.left (g * x * g⁻¹) p) := by
  rw [TwistedSpace.conj, TwistedSpace.conj, ← B.commute, ← B.mul_left, ← B.mul_left]
  congr 2
  group

/-- Two expressions of `gamma` give a conjugator carrying the torus image into itself. -/
theorem conj_mem_range {u : U →* H} {ξ : T →* U}
    (hU : ∀ a b : U, a * b = b * a)
    (hcent : ∀ x : H, (∀ z, x * u z = u z * x) → x ∈ u.range)
    {gamma : H} (hgamma : IsMulCommutative (Subgroup.centralizer ({gamma} : Set H)))
    {h₁ h₂ : H} {a₁ a₂ : T} (e₁ : gamma = MulAut.conj h₁ (u (ξ a₁)))
    (e₂ : gamma = MulAut.conj h₂ (u (ξ a₂))) (z : U) :
    MulAut.conj (h₂⁻¹ * h₁) (u z) ∈ u.range := by
  have mem : ∀ (h' : H) (a' : T), gamma = MulAut.conj h' (u (ξ a')) → ∀ w : U,
      MulAut.conj h' (u w) ∈ Subgroup.centralizer ({gamma} : Set H) := by
    intro h' a' e' w
    rw [Subgroup.mem_centralizer_iff]
    rintro _ rfl
    rw [e', ← map_mul, ← map_mul, ← map_mul, ← map_mul, hU]
  apply hcent
  intro w
  have hc := congrArg Subtype.val (hgamma.is_comm.comm ⟨_, mem h₁ a₁ e₁ z⟩ ⟨_, mem h₂ a₂ e₂ w⟩)
  simp only [Subgroup.coe_mul, MulAut.conj_apply] at hc ⊢
  calc h₂⁻¹ * h₁ * u z * (h₂⁻¹ * h₁)⁻¹ * u w
      = h₂⁻¹ * (h₁ * u z * h₁⁻¹ * (h₂ * u w * h₂⁻¹)) * h₂ := by group
    _ = h₂⁻¹ * (h₂ * u w * h₂⁻¹ * (h₁ * u z * h₁⁻¹)) * h₂ := by rw [hc]
    _ = u w * (h₂⁻¹ * h₁ * u z * (h₂⁻¹ * h₁)⁻¹) := by group

/-- Under a commutative centralizer, solutions of the torus equation form one orbit. -/
theorem pair_iff (B : TwistedSpace G X) {δO : X} {θ : G →* G}
    (hθ : ∀ g, B.right δO g = B.left (θ g) δO)
    {t : T →* G} {u : U →* H} {ξ : T →* U} {α : T →* T} {R : Subgroup C} {v : C →* G}
    (hT : ∀ a b : T, a * b = b * a) (hU : ∀ a b : U, a * b = b * a)
    (hθt : ∀ x, θ (t x) = t (α x)) (hθv : ∀ n, θ (v n) = v n)
    (hu : Function.Injective u)
    (hcent : ∀ x : H, (∀ z, x * u z = u z * x) → x ∈ u.range)
    (hker : ∀ x, ξ x = 1 → ∃ y, x = y * (α y)⁻¹)
    (hlift : ∀ y : H, u.range.map (MulAut.conj y).toMonoidHom = u.range →
      ∃ w ∈ diagramFixedWeyl R v t, ∀ x, MulAut.conj y (u (ξ x)) = u (ξ (w x)))
    {gamma : H} (hgamma : IsMulCommutative (Subgroup.centralizer ({gamma} : Set H)))
    (P : X → Prop)
    (hP : ∀ δ, P δ ↔ ∃ a g h, δ = B.conj g (B.left (t a) δO) ∧ gamma = MulAut.conj h (u (ξ a))) :
    ∀ δ₀, P δ₀ → ∀ δ, P δ ↔ B.IsConjugate ⊤ δ₀ δ := by
  intro δ₀ h₀P δ
  obtain ⟨a₀, g₀, h₀, e₀, f₀⟩ := (hP δ₀).mp h₀P
  rw [hP]
  constructor
  · rintro ⟨a, g, h, e, f⟩
    -- the conjugator `y` normalizes the torus image
    have hD : u.range.map (MulAut.conj (h⁻¹ * h₀)).toMonoidHom = u.range := by
      apply le_antisymm
      · rw [Subgroup.map_le_iff_le_comap]
        rintro _ ⟨z, rfl⟩
        exact conj_mem_range hU hcent hgamma f₀ f z
      · rintro _ ⟨z, rfl⟩
        refine ⟨MulAut.conj (h₀⁻¹ * h) (u z), conj_mem_range hU hcent hgamma f f₀ z, ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
    obtain ⟨w, ⟨n, -, hn⟩, hw⟩ := hlift _ hD
    have hy : MulAut.conj (h⁻¹ * h₀) (u (ξ a₀)) = u (ξ a) := by
      have := congrArg (MulAut.conj h⁻¹) (f₀.symm.trans f)
      simp only [MulAut.conj_apply] at this ⊢
      calc h⁻¹ * h₀ * u (ξ a₀) * (h⁻¹ * h₀)⁻¹
          = h⁻¹ * (h₀ * u (ξ a₀) * h₀⁻¹) * h⁻¹⁻¹ := by group
        _ = h⁻¹ * (h * u (ξ a) * h⁻¹) * h⁻¹⁻¹ := this
        _ = u (ξ a) := by group
    have hq : ξ ((w a₀)⁻¹ * a) = 1 := by
      rw [map_mul, map_inv, hu ((hw a₀).symm.trans hy), inv_mul_cancel]
    obtain ⟨z, hz⟩ := hker _ hq
    have ha : a = w a₀ * (z * (α z)⁻¹) := by rw [← hz, mul_inv_cancel_left]
    refine ⟨g₀⁻¹ * (v n)⁻¹ * (t z)⁻¹ * g, trivial, ?_⟩
    have hδ₀ : B.left (t a₀) δO = B.conj g₀⁻¹ δ₀ := by rw [e₀, conj_inv_conj]
    have key : B.left (t a) δO = B.conj ((v n)⁻¹ * (t z)⁻¹) (B.left (t a₀) δO) := by
      rw [conj_left B hθ, map_mul, map_inv, map_inv, hθv, hθt, ha, map_mul,
        map_mul, map_inv, hn, MulAut.conj_apply]
      have hc : t (w a₀) * t z = t z * t (w a₀) := by rw [← map_mul, ← map_mul, hT]
      rw [hn, MulAut.conj_apply] at hc
      congr 1
      calc v n * t a₀ * (v n)⁻¹ * (t z * (t (α z))⁻¹)
          = (v n * t a₀ * (v n)⁻¹ * t z) * (t (α z))⁻¹ := by group
        _ = (t z * (v n * t a₀ * (v n)⁻¹)) * (t (α z))⁻¹ := by rw [hc]
        _ = ((v n)⁻¹ * (t z)⁻¹)⁻¹ * t a₀ * ((v n)⁻¹ * (t (α z))⁻¹) := by group
    rw [e, key, hδ₀, ← TwistedSpace.conj_mul, ← TwistedSpace.conj_mul]
    congr 1
    group
  · rintro ⟨x, -, rfl⟩
    exact ⟨a₀, g₀ * x, h₀, by rw [e₀, TwistedSpace.conj_mul], f₀⟩

end Abstract

/-! ### The diagram -/

section Diagram

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

/-- The equation cuts out a single conjugacy class. -/
theorem geometricPair_iff (O : DiagramOrigin Z B) (gamma : D.H.affinePoints 𝔸)
    (hgamma : IsMulCommutative (Subgroup.centralizer ({gamma} : Set (D.H.affinePoints 𝔸)))) :
    ∀ δ₀, O.GeometricPair gamma δ₀ → ∀ δ, O.GeometricPair gamma δ ↔ B.IsConjugate ⊤ δ₀ δ := by
  have hθ : ∀ g, B.right O.δ g = B.left (D.G.affinePointsTarget D.θ.asIso.hom 𝔸 g) O.δ := by
    intro g
    have h1 : B.left (B.ad O.δ g) O.δ = B.right O.δ g := (B.chart O.δ).apply_symm_apply _
    have h2 : B.ad O.δ g = D.G.affinePointsTarget D.θ.asIso.hom 𝔸 g :=
      DFunLike.congr_fun O.action g
    rw [← h1, h2]
  have hθt : ∀ x, D.G.affinePointsTarget D.θ.asIso.hom 𝔸 (affinePointsTarget D.T.toGrp D.t 𝔸 x) =
      affinePointsTarget D.T.toGrp D.t 𝔸 (affinePointsTarget D.T.toGrp D.α.asIso.hom 𝔸 x) := by
    intro x
    rw [← affinePointsTarget_comp, D.restrict, affinePointsTarget_comp]
  have hθv : ∀ n, D.G.affinePointsTarget D.θ.asIso.hom 𝔸
      (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 n) =
        D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 n := by
    intro n
    have e : (D.p ≫ D.i ≫ D.incl) ≫ D.θ.asIso.hom = D.p ≫ D.i ≫ D.incl := by
      rw [Category.assoc, Category.assoc, D.neutral.comp_eq]
    rw [← affinePointsTarget_comp, e]
  have : Infinite (SeparableClosure F) := infinite_separableClosure
  exact pair_iff B hθ (points_mul_comm D.T) (points_mul_comm D.U) hθt hθv
    (affinePointsTarget_injective D.u D.maxU.2.1)
    (fun x hx => mem_range_of_commute D.redH D.u D.maxU x hx)
    (fun x hx => (D.quotient.2 x).mp hx) D.weyl.lift hgamma (O.GeometricPair gamma)
    (fun _ => Iff.rfl)

/-- An unramified diagram supplies a solution, and the rational solutions are the
rational points of its geometric class. -/
theorem unramified_base (O : DiagramOrigin Z B) (gamma : D.H.affinePoints 𝔸)
    (hgamma : IsMulCommutative (Subgroup.centralizer ({gamma} : Set (D.H.affinePoints 𝔸))))
    [MulAction (SeparableClosure F ≃ₐ[F] SeparableClosure F) X] {ε : D.H.affinePoints 𝔸}
    (Q : DiagramUnramified O ε) (c : affinePoints Q.pair.B.toGrp 𝔸) (h : D.H.affinePoints 𝔸)
    (hc : gamma = MulAut.conj h (affinePointsTarget Q.pair.B.toGrp (Q.pair.b ≫ Q.pair.k) 𝔸 c)) :
    (∃ a, affinePointsTarget Q.pair.S.toGrp Q.pair.π 𝔸 a * Q.pair.e = c) ∧
    ∀ a, affinePointsTarget Q.pair.S.toGrp Q.pair.π 𝔸 a * Q.pair.e = c →
      O.GeometricPair gamma
          (B.left (affinePointsTarget Q.pair.S.toGrp Q.pair.s 𝔸 a) Q.point.twist.base) ∧
        {δ | (∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, σ • δ = δ) ∧
            O.GeometricPair gamma δ} =
          rationalGeometricClass B (SeparableClosure F ≃ₐ[F] SeparableClosure F) ⊤
            (B.left (affinePointsTarget Q.pair.S.toGrp Q.pair.s 𝔸 a) Q.point.twist.base) := by
  refine ⟨?_, fun a ha => ?_⟩
  · obtain ⟨a, ha⟩ := Q.pair.quotient.1 (c * Q.pair.e⁻¹)
    exact ⟨a, by rw [ha, inv_mul_cancel_right]⟩
  have hbase : Q.point.twist.base =
      B.conj (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 Q.pair.g₀)
        (B.left (affinePointsTarget D.T.toGrp D.t 𝔸 Q.coordinate.ν) O.δ) := by
    rw [← Q.point.transform, conj_conj_inv]
  have hδ₀ : B.left (affinePointsTarget Q.pair.S.toGrp Q.pair.s 𝔸 a) Q.point.twist.base =
      B.conj (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 Q.pair.g₀)
        (B.left (affinePointsTarget D.T.toGrp D.t 𝔸
          (diagramExtensionPoints (G := Q.pair.S.toGrp) (H := D.T.toGrp)
            (CommGroupScheme.groupHom Q.pair.c.hom) a * Q.coordinate.ν)) O.δ) := by
    rw [hbase, left_conj, ← B.mul_left, ← conjugatesTori_points Q.pair.conjG a, ← map_mul]
  have hπ : diagramExtensionPoints (G := Q.pair.B.toGrp) (H := D.U.toGrp)
      (CommGroupScheme.groupHom Q.pair.d.hom) (affinePointsTarget Q.pair.S.toGrp Q.pair.π 𝔸 a) =
        diagramExtensionPoints D.ξ (diagramExtensionPoints (G := Q.pair.S.toGrp) (H := D.T.toGrp)
          (CommGroupScheme.groupHom Q.pair.c.hom) a) := by
    rw [affinePointsTarget_eq_diagramExtensionPoints, Q.pair.compare, diagramExtensionPoints_comp,
      diagramExtensionPoints_comp]
    exact diagramExtensionPoints_inv_hom Q.pair.d.symm _
  have hξ : diagramExtensionPoints D.ξ
      (diagramExtensionPoints (G := Q.pair.S.toGrp) (H := D.T.toGrp)
        (CommGroupScheme.groupHom Q.pair.c.hom) a * Q.coordinate.ν) =
      diagramExtensionPoints (G := Q.pair.B.toGrp) (H := D.U.toGrp)
        (CommGroupScheme.groupHom Q.pair.d.hom) c := by
    rw [map_mul, ← hπ, Q.coordinate.image, ← map_mul, ha]
  have hγ : gamma = MulAut.conj (h * (D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸 Q.pair.h)⁻¹)
      (affinePointsTarget D.U.toGrp D.u 𝔸 (diagramExtensionPoints D.ξ
        (diagramExtensionPoints (G := Q.pair.S.toGrp) (H := D.T.toGrp)
          (CommGroupScheme.groupHom Q.pair.c.hom) a * Q.coordinate.ν))) := by
    rw [hξ, conjugatesTori_points Q.pair.conjH c, hc]
    simp only [MulAut.conj_apply]
    group
  have hpair : O.GeometricPair gamma
      (B.left (affinePointsTarget Q.pair.S.toGrp Q.pair.s 𝔸 a) Q.point.twist.base) :=
    ⟨_, _, _, hδ₀, hγ⟩
  refine ⟨hpair, ?_⟩
  ext δ
  exact and_congr_right fun _ => geometricPair_iff O gamma hgamma _ hpair δ

end Diagram

end DiagramGeometricClassProof

open DiagramGeometricClassProof in
/-- Proof of `DiagramGeometricClassStatement`. -/
theorem diagramGeometricClass : DiagramGeometricClassStatement.{u, v} := by
  intro F _ _ _ _ _ D Z X A Γ B O gamma hgamma
  refine ⟨geometricPair_iff O gamma hgamma, ?_⟩
  intro _ ε Q c h hc
  exact unramified_base O gamma hgamma Q c h hc

end Langlands.Endoscopy.Weighted
