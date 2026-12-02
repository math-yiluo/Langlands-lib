import Langlands.AbelianScheme.CurveJacobianPair
import WeilConjectures.AlgebraicGeometry.Modules.ZeroLocus
import WeilConjectures.AlgebraicGeometry.Modules.Endomorphism
import WeilConjectures.AlgebraicGeometry.Curve.RiemannRoch
import WeilConjectures.AlgebraicGeometry.Sites.EtaleHom
import WeilConjectures.AlgebraicGeometry.Hilbert.Defs

/-! # The pencil of divisors spanned by two sections of a line bundle on a curve -/

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

namespace Langlands.AbelianScheme.CurveHilbertPencil

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))

/-- The affine line `𝔸¹_T` over a `k`-scheme `T`, as a `k`-scheme. -/
def line (T : Over (Spec (.of k))) : Over (Spec (.of k)) :=
  Over.mk (𝔸(PUnit.{u + 1}; T.left) ↘ T.left ≫ T.hom)

/-- The projection `𝔸¹_T ⟶ T`. -/
def lineProj (T : Over (Spec (.of k))) : line T ⟶ T :=
  Over.homMk (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)

/-- The zero section `T ⟶ 𝔸¹_T`. -/
def lineZero (T : Over (Spec (.of k))) : T ⟶ line T :=
  Over.homMk (AffineSpace.zeroSection PUnit.{u + 1} T.left) (by simp [line])

@[reassoc (attr := simp)]
lemma lineZero_lineProj (T : Over (Spec (.of k))) : lineZero T ≫ lineProj T = 𝟙 T := by
  ext1
  simp [lineZero, lineProj]

/-- The coordinate `t` of `𝔸¹_T`, as a global function on `C ×_k 𝔸¹_T`. -/
def coordX (T : Over (Spec (.of k))) : Γ(pullback c (line T).hom, ⊤) :=
  (pullback.snd c (line T).hom).appTop (AffineSpace.coord T.left PUnit.unit)

variable {T : Over (Spec (.of k))} {M L : (pullback c T.hom).Modules}
  [SheafOfModules.IsInvertible.{u, u, u} M] [SheafOfModules.IsInvertible.{u, u, u} L]

/-- The pull-back `q : C ×_k 𝔸¹_T ⟶ C ×_k T`. -/
abbrev q (T : Over (Spec (.of k))) : pullback c (line T).hom ⟶ pullback c T.hom :=
  baseChangeMap c (lineProj T)

/-- The pencil `σ₁ + t σ₂` of two morphisms `σ₁ σ₂ : M ⟶ L` on `C ×_k T`, a morphism of
modules on `C ×_k 𝔸¹_T`. -/
def pencilHom (σ₁ σ₂ : M ⟶ L) :
    (Modules.pullback (q c T)).obj M ⟶ (Modules.pullback (q c T)).obj L :=
  (Modules.pullback (q c T)).map σ₁ +
    ((Modules.pullback (q c T)).obj M).smulHom (coordX c T) ≫ (Modules.pullback (q c T)).map σ₂

lemma comap_zeroLocus_pencilHom (σ₁ σ₂ : M ⟶ L) {Y : Scheme.{u}}
    (g : Y ⟶ pullback c (line T).hom) :
    (Modules.Hom.zeroLocus (pencilHom c σ₁ σ₂)).comap g =
      Modules.Hom.zeroLocus ((Modules.pullback g).map ((Modules.pullback (q c T)).map σ₁) +
        ((Modules.pullback g).obj ((Modules.pullback (q c T)).obj M)).smulHom
          (g.appTop (coordX c T)) ≫
            (Modules.pullback g).map ((Modules.pullback (q c T)).map σ₂)) := by
  have : SheafOfModules.IsInvertible.{u, u, u} ((Modules.pullback (q c T)).obj M) :=
    .pullback inferInstance
  have : SheafOfModules.IsInvertible.{u, u, u} ((Modules.pullback (q c T)).obj L) :=
    .pullback inferInstance
  rw [Modules.Hom.comap_zeroLocus, pencilHom, Functor.map_add, Functor.map_comp,
    Modules.pullback_map_smulHom]

omit [SheafOfModules.IsInvertible.{u, u, u} M] [SheafOfModules.IsInvertible.{u, u, u} L] in
/-- Multiplying by a unit does not change the zero scheme. -/
lemma zeroLocus_smulHom_comp {X : Scheme.{u}} {M N : X.Modules} (a : Γ(X, ⊤)ˣ) (β : M ⟶ N) :
    Modules.Hom.zeroLocus (M.smulHom (a : Γ(X, ⊤)) ≫ β) = Modules.Hom.zeroLocus β :=
  have := Scheme.Modules.isIso_smulHom_units M a
  Modules.Hom.zeroLocus_eq_of_arrowIso _ _
    (Arrow.isoMk (asIso (M.smulHom (a : Γ(X, ⊤)))) (Iso.refl _) (by simp))

/-- The fibre of `C ×_k 𝔸¹_T ⟶ 𝔸¹_T` at `s` is the base change of `C ×_k T` along
`Spec κ(s) ⟶ T`. -/
lemma isPullback_fiberι_q (s : (line T).left) :
    IsPullback ((pullback.snd c (line T).hom).fiberι s ≫ q c T)
      ((pullback.snd c (line T).hom).fiberToSpecResidueField s) (pullback.snd c T.hom)
      ((line T).left.fromSpecResidueField s ≫ (lineProj T).left) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (isPullback_baseChangeMap c (lineProj T))

/-- Pulling back ideal sheaves along a base change of a flat, surjective, quasi-compact
morphism is injective (fpqc descent). -/
lemma eq_of_comap_eq_of_isPullback {X X' S S' : Scheme.{u}} {g' : X' ⟶ X} {π' : X' ⟶ S'}
    {π : X ⟶ S} {g : S' ⟶ S} (h : IsPullback g' π' π g) [Flat g] [Surjective g]
    [QuasiCompact g] {J J' : X.IdealSheafData} (hJ : J.comap g' = J'.comap g') : J = J' := by
  have : Flat g' := MorphismProperty.of_isPullback h.flip ‹_›
  have : Surjective g' := MorphismProperty.of_isPullback h.flip ‹_›
  have : QuasiCompact g' := MorphismProperty.of_isPullback h.flip ‹_›
  refine Scheme.IdealSheafData.eq_of_forall_comap_eq_of_mem_fpqcTopology
    (Precoverage.generate_mem_toGrothendieck g'.singleton_mem_fpqcPrecoverage) ?_
  rintro Y f ⟨Z, a, b, hb, rfl⟩
  obtain ⟨⟩ := hb
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hJ]

omit [SheafOfModules.IsInvertible.{u, u, u} M] [SheafOfModules.IsInvertible.{u, u, u} L] in
lemma smulHom_neg {X : Scheme.{u}} (N : X.Modules) (a : Γ(X, ⊤)) :
    N.smulHom (-a) = -N.smulHom a :=
  eq_neg_of_add_eq_zero_left
    ((N.smulHom_add _ _).symm.trans (by rw [neg_add_cancel, N.smulHom_zero]))

/-- The coordinate `t`, restricted to the fibre of `C ×_k 𝔸¹_T ⟶ 𝔸¹_T` at `s`, is the constant
`t(s) ∈ κ(s)`. -/
lemma fiberι_appTop_coordX (s : (line T).left) :
    ((pullback.snd c (line T).hom).fiberι s).appTop (coordX c T) =
      ((pullback.snd c (line T).hom).fiberToSpecResidueField s).appTop
        (((line T).left.fromSpecResidueField s).appTop (AffineSpace.coord T.left PUnit.unit)) := by
  rw [coordX, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop,
    ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, Scheme.Hom.fiber_fac]

/-- **The fibres of the pencil.** Let `T` be the spectrum of a field, let `σ₁ σ₂ : M ⟶ L` be
morphisms of invertible modules on `C_T` whose zero schemes are two distinct points `D₁ ≠ D₂` of
`Hilb^d_{C/k}(T)`. Then at every point `s` of `𝔸¹_T` the zero scheme of `σ₁ + t σ₂` restricts to an
effective Cartier divisor on the fibre `C_{κ(s)}`: if `t(s) = 0` it is the base change of `D₁`,
and otherwise it is the zero scheme of the nonzero morphism `σ₁ + t(s) σ₂` on the integral
scheme `C_{κ(s)}`. -/
lemma isInvertible_comap_fiberι_pencil [SmoothOfRelativeDimension 1 c] [GeometricallyConnected c]
    [IsAffine T.left] [Subsingleton T.left] [IsIntegral T.left] {d : ℕ}
    {σ₁ σ₂ : M ⟶ L} {D₁ D₂ : (hilbertPresheaf c d).obj (.op T)}
    (h₁ : Modules.Hom.zeroLocus σ₁ = D₁.1) (h₂ : Modules.Hom.zeroLocus σ₂ = D₂.1)
    (hne : D₁.1 ≠ D₂.1) (s : (line T).left) :
    ((Modules.Hom.zeroLocus (pencilHom c σ₁ σ₂)).comap
      ((pullback.snd c (line T).hom).fiberι s)).IsInvertible := by
  set g := (pullback.snd c (line T).hom).fiberι s
  set h := (line T).left.fromSpecResidueField s ≫ (lineProj T).left
  have hsq := isPullback_fiberι_q c s
  have : Surjective h := ⟨fun x ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have : QuasiCompact h := HasAffineProperty.iff_of_isAffine.mpr (by infer_instance)
  have : SheafOfModules.IsInvertible.{u, u, u} ((Modules.pullback (q c T)).obj M) :=
    .pullback inferInstance
  have : SheafOfModules.IsInvertible.{u, u, u} ((Modules.pullback (q c T)).obj L) :=
    .pullback inferInstance
  have hZ (σ : M ⟶ L) : Modules.Hom.zeroLocus ((Modules.pullback g).map
      ((Modules.pullback (q c T)).map σ)) = (Modules.Hom.zeroLocus σ).comap (g ≫ q c T) := by
    rw [Scheme.IdealSheafData.comap_comp, Modules.Hom.comap_zeroLocus,
      Modules.Hom.comap_zeroLocus]
  rw [comap_zeroLocus_pencilHom, fiberι_appTop_coordX]
  set r := ((line T).left.fromSpecResidueField s).appTop (AffineSpace.coord T.left PUnit.unit)
  have hF := Modules.isField_Γ_Spec_residueField s
  by_cases hr : r = 0
  · rw [hr, map_zero, Modules.smulHom_zero, zero_comp, add_zero, hZ, h₁]
    exact (IsHilbertSubscheme.isInvertible D₁.2).comap_of_isPullback D₁.2.2.1 hsq
  · obtain ⟨b, hb⟩ := hF.mul_inv_cancel hr
    let u : Γ((pullback.snd c (line T).hom).fiber s, ⊤)ˣ := Units.map
      ((pullback.snd c (line T).hom).fiberToSpecResidueField s).appTop.hom.toMonoidHom
      (IsUnit.of_mul_eq_one b hb).unit
    have hu : (u : Γ((pullback.snd c (line T).hom).fiber s, ⊤)) =
        ((pullback.snd c (line T).hom).fiberToSpecResidueField s).appTop r := rfl
    have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    have := GeometricallyIrreducible.of_smooth_of_geometricallyConnected c
    have : GeometricallyIntegral c := .of_geometricallyReduced_of_geometricallyIrreducible c
    have : SheafOfModules.IsInvertible.{u, u, u}
        ((Modules.pullback g).obj ((Modules.pullback (q c T)).obj M)) := .pullback inferInstance
    have : SheafOfModules.IsInvertible.{u, u, u}
        ((Modules.pullback g).obj ((Modules.pullback (q c T)).obj L)) := .pullback inferInstance
    refine Modules.Hom.isInvertible_zeroLocus fun h0 ↦ hne ?_
    rw [← hu] at h0
    have hEq : Modules.Hom.zeroLocus ((Modules.pullback g).map
        ((Modules.pullback (q c T)).map σ₁)) = Modules.Hom.zeroLocus ((Modules.pullback g).map
        ((Modules.pullback (q c T)).map σ₂)) := by
      rw [eq_neg_of_add_eq_zero_left h0, ← Preadditive.neg_comp, ← smulHom_neg,
        ← Units.val_neg, zeroLocus_smulHom_comp]
    rw [hZ, hZ, h₁, h₂] at hEq
    exact eq_of_comap_eq_of_isPullback hsq hEq

omit [SheafOfModules.IsInvertible.{u, u, u} M] [SheafOfModules.IsInvertible.{u, u, u} L] in
lemma zeroLocus_pullback_map_pullback_map {X Y Z : Scheme.{u}} {M L : Z.Modules}
    [SheafOfModules.IsInvertible.{u, u, u} M] [SheafOfModules.IsInvertible.{u, u, u} L]
    (g : X ⟶ Y) (f : Y ⟶ Z) (σ : M ⟶ L) :
    Modules.Hom.zeroLocus ((Modules.pullback g).map ((Modules.pullback f).map σ)) =
      (Modules.Hom.zeroLocus σ).comap (g ≫ f) := by
  have : SheafOfModules.IsInvertible.{u, u, u} ((Modules.pullback f).obj M) :=
    .pullback inferInstance
  have : SheafOfModules.IsInvertible.{u, u, u} ((Modules.pullback f).obj L) :=
    .pullback inferInstance
  rw [Scheme.IdealSheafData.comap_comp, Modules.Hom.comap_zeroLocus, Modules.Hom.comap_zeroLocus]

/-- The pencil `σ₁ + t σ₂` restricts to `σ₁` along the zero section of `𝔸¹_T`. -/
lemma comap_lineZero_zeroLocus_pencilHom (σ₁ σ₂ : M ⟶ L) :
    (Modules.Hom.zeroLocus (pencilHom c σ₁ σ₂)).comap (baseChangeMap c (lineZero T)) =
      Modules.Hom.zeroLocus σ₁ := by
  have h0 : (baseChangeMap c (lineZero T)).appTop (coordX c T) = 0 := by
    rw [coordX, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, pullback.lift_snd,
      Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
    simp only [lineZero, Over.homMk_left]
    have hz : (AffineSpace.zeroSection PUnit.{u + 1} T.left).appTop
        (AffineSpace.coord T.left PUnit.unit) = 0 := AffineSpace.zeroSection_appTop_coord _ _ _
    exact (congrArg (pullback.snd c T.hom).appTop hz).trans (map_zero _)
  rw [comap_zeroLocus_pencilHom, h0, Modules.smulHom_zero, zero_comp, add_zero,
    zeroLocus_pullback_map_pullback_map, ← baseChangeMap_comp, lineZero_lineProj, baseChangeMap_id,
    Scheme.IdealSheafData.comap_id]

/-- **The pencil is a family of divisors.** Let `T` be the spectrum of a field, and let
`σ₁ σ₂ : M ⟶ L` be morphisms of invertible modules on `C_T` whose zero schemes are two distinct
points `D₁ ≠ D₂` of `Hilb^d_{C/k}(T)`. Then the zero scheme of the pencil `σ₁ + t σ₂` on
`C ×_k 𝔸¹_T` is a point of `Hilb^d_{C/k}(𝔸¹_T)`. -/
lemma isHilbertSubscheme_pencil [SmoothOfRelativeDimension 1 c] [IsProper c]
    [GeometricallyConnected c] [IsAffine T.left] [Subsingleton T.left] [IsIntegral T.left]
    {d : ℕ} {σ₁ σ₂ : M ⟶ L} {D₁ D₂ : (hilbertPresheaf c d).obj (.op T)}
    (h₁ : Modules.Hom.zeroLocus σ₁ = D₁.1) (h₂ : Modules.Hom.zeroLocus σ₂ = D₂.1)
    (hne : D₁.1 ≠ D₂.1) :
    IsHilbertSubscheme c d (line T) (Modules.Hom.zeroLocus (pencilHom c σ₁ σ₂)) := by
  set Z := Modules.Hom.zeroLocus (pencilHom c σ₁ σ₂)
  have : SmoothOfRelativeDimension 1 (pullback.snd c (line T).hom) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange 1).of_isPullback
      (IsPullback.of_hasPullback c (line T).hom) ‹_›
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : SheafOfModules.IsInvertible.{u, u, u} ((Modules.pullback (q c T)).obj M) :=
    .pullback inferInstance
  have : SheafOfModules.IsInvertible.{u, u, u} ((Modules.pullback (q c T)).obj L) :=
    .pullback inferInstance
  obtain ⟨hinv, hflat⟩ :=
    (Modules.Hom.isLocallyPrincipal_zeroLocus (pencilHom c σ₁ σ₂)).isInvertible_and_flat
      (pullback.snd c (line T).hom) (isInvertible_comap_fiberι_pencil c h₁ h₂ hne)
  obtain ⟨hfin, hlfp⟩ := hinv.isFinite_and_locallyOfFinitePresentation _ hflat
  refine ⟨hfin, hflat, hlfp, fun t ↦ ?_⟩
  have hsq : IsPullback ((Z.comapIso (baseChangeMap c (lineZero T))).hom ≫ pullback.snd _ _)
      ((Z.comap (baseChangeMap c (lineZero T))).subschemeι ≫ pullback.snd c T.hom)
      (Z.subschemeι ≫ pullback.snd c (line T).hom) (lineZero T).left :=
    ((IsPullback.of_hasPullback (baseChangeMap c (lineZero T)) Z.subschemeι).flip.paste_vert
      (isPullback_baseChangeMap c (lineZero T))).of_iso' (Z.comapIso _) (Iso.refl _) (Iso.refl _)
      (Iso.refl _) (by simp) (by simp) (by simp) (by simp)
  have : IsIntegral (line T).left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T.left)
  rw [(Scheme.Hom.isLocallyConstant_finrank _).apply_eq_of_preconnectedSpace t
    ((lineZero T).left t₀), ← Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq t₀]
  have hZ : Z.comap (baseChangeMap c (lineZero T)) = D₁.1 := by
    rw [comap_lineZero_zeroLocus_pencilHom, h₁]
  rw [hZ]
  exact D₁.2.2.2.2 t₀

omit [SheafOfModules.IsInvertible.{u, u, u} M] [SheafOfModules.IsInvertible.{u, u, u} L] in
/-- Multiplying a morphism of modules on `Y` by a global function. -/
def penAt {X Y : Scheme.{u}} {M L : X.Modules} (g : Y ⟶ X) (a : Γ(Y, ⊤)) (σ₁ σ₂ : M ⟶ L) :
    (Modules.pullback g).obj M ⟶ (Modules.pullback g).obj L :=
  (Modules.pullback g).map σ₁ + ((Modules.pullback g).obj M).smulHom a ≫ (Modules.pullback g).map σ₂

omit [SheafOfModules.IsInvertible.{u, u, u} M] [SheafOfModules.IsInvertible.{u, u, u} L] in
lemma zeroLocus_penAt_pullback_map {W Y X : Scheme.{u}} {M L : X.Modules} (h : W ⟶ Y)
    (f : Y ⟶ X) (a : Γ(W, ⊤)) (σ₁ σ₂ : M ⟶ L) :
    Modules.Hom.zeroLocus (penAt h a ((Modules.pullback f).map σ₁) ((Modules.pullback f).map σ₂)) =
      Modules.Hom.zeroLocus (penAt (h ≫ f) a σ₁ σ₂) :=
  Modules.Hom.zeroLocus_eq_of_arrowIso _ _ (Arrow.isoMk ((Modules.pullbackComp h f).app M)
    ((Modules.pullbackComp h f).app L) (by
      dsimp only [Arrow.mk_hom, penAt, Iso.app_hom]
      have hn := Modules.smulHom_naturality ((Modules.pullbackComp h f).hom.app M) a
      rw [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, ← reassoc_of% hn,
        ← (Modules.pullbackComp h f).hom.naturality σ₁,
        ← (Modules.pullbackComp h f).hom.naturality σ₂, Functor.comp_map, Functor.comp_map]))

omit [SheafOfModules.IsInvertible.{u, u, u} M] [SheafOfModules.IsInvertible.{u, u, u} L] in
lemma zeroLocus_penAt_swap {X Y : Scheme.{u}} {M L : X.Modules} (g : Y ⟶ X) (u : Γ(Y, ⊤)ˣ)
    (σ₁ σ₂ : M ⟶ L) :
    Modules.Hom.zeroLocus (penAt g u σ₁ σ₂) =
      Modules.Hom.zeroLocus (penAt g ((u⁻¹ : Γ(Y, ⊤)ˣ) : Γ(Y, ⊤)) σ₂ σ₁) := by
  rw [← zeroLocus_smulHom_comp u⁻¹ (penAt g u σ₁ σ₂)]
  congr 1
  rw [penAt, penAt, Preadditive.comp_add, ← Category.assoc, ← Modules.smulHom_mul, Units.mul_inv,
    Modules.smulHom_one, Category.id_comp, add_comm]

/-- **The pencil on the overlap.** If `ι τ : V ⟶ 𝔸¹_T` agree over `T` and the coordinates
`t ∘ ι` and `t ∘ τ` are inverse units, then `σ₁ + t σ₂` pulled back by `ι` and `σ₂ + t σ₁`
pulled back by `τ` have the same zero scheme. -/
lemma comap_zeroLocus_pencilHom_eq_swap {V : Over (Spec (.of k))} (ι τ : V ⟶ line T)
    (hιτ : ι ≫ lineProj T = τ ≫ lineProj T) (u : Γ(pullback c V.hom, ⊤)ˣ)
    (hι : (baseChangeMap c ι).appTop (coordX c T) = u)
    (hτ : (baseChangeMap c τ).appTop (coordX c T) = ((u⁻¹ : Γ(pullback c V.hom, ⊤)ˣ) : _))
    (σ₁ σ₂ : M ⟶ L) :
    (Modules.Hom.zeroLocus (pencilHom c σ₁ σ₂)).comap (baseChangeMap c ι) =
      (Modules.Hom.zeroLocus (pencilHom c σ₂ σ₁)).comap (baseChangeMap c τ) := by
  rw [comap_zeroLocus_pencilHom, comap_zeroLocus_pencilHom, hι, hτ]
  change Modules.Hom.zeroLocus (penAt (baseChangeMap c ι) u ((Modules.pullback (q c T)).map σ₁)
      ((Modules.pullback (q c T)).map σ₂)) = Modules.Hom.zeroLocus (penAt (baseChangeMap c τ)
      ((u⁻¹ : Γ(pullback c V.hom, ⊤)ˣ) : _) ((Modules.pullback (q c T)).map σ₂)
      ((Modules.pullback (q c T)).map σ₁))
  rw [zeroLocus_penAt_pullback_map, zeroLocus_penAt_pullback_map, zeroLocus_penAt_swap _ u,
    q, ← baseChangeMap_comp, ← baseChangeMap_comp, hιτ]

/-- The locus `D(t) ⊆ 𝔸¹_T` where the coordinate `t` is invertible, as a `k`-scheme. -/
def lineUnits (T : Over (Spec (.of k))) : Over (Spec (.of k)) :=
  Over.mk ((𝔸(PUnit.{u + 1}; T.left).basicOpen (AffineSpace.coord T.left PUnit.unit)).ι ≫
    (line T).hom)

/-- The inclusion `D(t) ⊆ 𝔸¹_T`. -/
def lineUnitsι (T : Over (Spec (.of k))) : lineUnits T ⟶ line T :=
  Over.homMk (𝔸(PUnit.{u + 1}; T.left).basicOpen (AffineSpace.coord T.left PUnit.unit)).ι

/-- The inversion `D(t) ⟶ 𝔸¹_T`, `t ↦ t⁻¹`. -/
def lineUnitsInv (T : Over (Spec (.of k))) : lineUnits T ⟶ line T :=
  Over.homMk (AffineSpace.homOfVector
    ((𝔸(PUnit.{u + 1}; T.left).basicOpen (AffineSpace.coord T.left PUnit.unit)).ι ≫
      𝔸(PUnit.{u + 1}; T.left) ↘ T.left)
    (fun _ ↦ Units.val
      (𝔸(PUnit.{u + 1}; T.left).basicOpenUnit (AffineSpace.coord T.left PUnit.unit))⁻¹))
    (by simp [line, lineUnits])

/-- **The pencil on the overlap of the two charts.** On `D(t) ⊆ 𝔸¹_T`, the zero scheme of
`σ₁ + t σ₂` agrees with the pull-back of the zero scheme of `σ₂ + t σ₁` along `t ↦ t⁻¹`. -/
lemma comap_lineUnits_zeroLocus_pencilHom (σ₁ σ₂ : M ⟶ L) :
    (Modules.Hom.zeroLocus (pencilHom c σ₁ σ₂)).comap (baseChangeMap c (lineUnitsι T)) =
      (Modules.Hom.zeroLocus (pencilHom c σ₂ σ₁)).comap (baseChangeMap c (lineUnitsInv T)) := by
  set U := 𝔸(PUnit.{u + 1}; T.left).basicOpen (AffineSpace.coord T.left PUnit.unit)
  let v := 𝔸(PUnit.{u + 1}; T.left).basicOpenUnit (AffineSpace.coord T.left PUnit.unit)
  let w : Γ(pullback c (lineUnits T).hom, ⊤)ˣ :=
    Units.map (pullback.snd c (lineUnits T).hom).appTop.hom.toMonoidHom v
  have hsnd (φ : lineUnits T ⟶ line T) : (baseChangeMap c φ).appTop (coordX c T) =
      (pullback.snd c (lineUnits T).hom).appTop
        (φ.left.appTop (AffineSpace.coord T.left PUnit.unit)) := by
    rw [coordX, ← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, pullback.lift_snd,
      Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
  refine comap_zeroLocus_pencilHom_eq_swap c (lineUnitsι T) (lineUnitsInv T) ?_ w ?_ ?_ σ₁ σ₂
  · ext1
    simp [lineUnitsι, lineUnitsInv, lineProj]
  · rw [hsnd]
    rfl
  · rw [hsnd, Units.coe_map_inv]
    have hv := AffineSpace.homOfVector_appTop_coord (S := T.left) (n := PUnit.{u + 1})
      (U.ι ≫ 𝔸(PUnit.{u + 1}; T.left) ↘ T.left) (fun _ ↦ Units.val v⁻¹) PUnit.unit
    exact congrArg (pullback.snd c (lineUnits T).hom).appTop hv


end Langlands.AbelianScheme.CurveHilbertPencil
