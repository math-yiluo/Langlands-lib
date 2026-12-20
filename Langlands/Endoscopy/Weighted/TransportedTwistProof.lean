import Langlands.Endoscopy.Weighted.TransportedTwist
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.Endoscopy.Weighted.HenselianFixedCosetReduction
import Langlands.Endoscopy.Weighted.FixedNeutralPoints
import Langlands.Endoscopy.Weighted.IntegralFixedCosetCompletedProof
import Langlands.Endoscopy.Weighted.PrimeToFixedProof
import Langlands.Endoscopy.Weighted.CentralizerModelReductionProof
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.GroupScheme.Rational.ParabolicPointConjugation
import Langlands.GroupScheme.SchemeActionRationalPoints

/-! # Descent and transport for twists of a tame point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField

universe u v

namespace TransportedTwist

section Points

variable {A : Type*} [Group A] {X : Type*}

private theorem ad_conjugate (B : TwistedSpace A X) (y x : A) (p : X) :
    B.ad (B.conj y⁻¹ p) (MulAut.conj y x) = MulAut.conj y (B.ad p x) := by
  rw [TwistedSpace.conj, inv_inv, B.commute, B.right_eq_left_ad, B.ad_left, B.ad_left]
  change y * (B.ad p y⁻¹ * B.ad p (y * x * y⁻¹) * (B.ad p y⁻¹)⁻¹) * y⁻¹ = y * B.ad p x * y⁻¹
  rw [map_mul, map_mul, map_inv]
  group

private theorem fixed_coordinate (τ σ : A →* A) (y : A)
    (hστ : σ (τ y) = τ (σ y)) (hd : τ ((σ y)⁻¹ * y) = (σ y)⁻¹ * y) :
    σ (y * (τ y)⁻¹) = y * (τ y)⁻¹ := by
  rw [map_mul, map_inv, hστ]
  rw [map_mul, map_inv] at hd
  calc
    _ = σ y * ((τ (σ y))⁻¹ * τ y) * (τ y)⁻¹ := by group
    _ = _ := by rw [hd]; group

private theorem isotropy_map (τ τ' : A →* A) (e : MulAut A) (N : Subgroup A)
    (h : ∀ x, τ' (e x) = e (τ x)) :
    twistIsotropy τ' (N.map e.toMonoidHom) = (twistIsotropy τ N).map e.toMonoidHom := by
  rw [twistIsotropy, twistIsotropy, Subgroup.map_sup]
  congr 1
  have hc : (Subgroup.center A).map e.toMonoidHom = Subgroup.center A := Subgroup.map_center_eq e
  ext z
  obtain ⟨x, rfl⟩ := e.surjective z
  have hmem (P : Subgroup A) : e x ∈ P.map e.toMonoidHom ↔ x ∈ P :=
    Subgroup.mem_map_iff_mem e.injective
  rw [hmem]
  change (e x ∈ Subgroup.center A ∧ τ' (e x) = e x) ↔ (x ∈ Subgroup.center A ∧ τ x = x)
  rw [h, e.injective.eq_iff, ← hc, hmem, hc]

end Points

section Descent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {M : IntegralModel ↥𝒪[F] F G} {X : Type v}
  {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  (T : HyperspecialTwistData M B)

local notation "A" => CommAlgCat.of F (SeparableClosure F)

private theorem isotropy_fixed :
    T.I ≤ (B.ad T.base).toMonoidHom.eqLocus (MonoidHom.id _) := by
  refine sup_le inf_le_right ?_
  rintro _ ⟨d, rfl⟩
  change (B.ad T.base).toMonoidHom (T.D.affinePointsTarget T.i A d) =
    T.D.affinePointsTarget T.i A d
  rw [T.action, affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc,
    ← Grp.comp_hom_hom, T.neutral.comp_eq]

private theorem rational_coordinate [IsAffine G.X.left] (y : G.affinePoints A)
    (hy : y ∈ twistLocus (SeparableClosure F ≃ₐ[F] SeparableClosure F) ⊤ T.I) :
    ∃ h : rationalPoints G, B.left (twistRationalMap F G h) T.origin = B.conj y⁻¹ T.base := by
  -- First descend the coordinate relative to the base point, then change to the origin.
  let τ := (B.ad T.base).toMonoidHom
  have hfix : y * (τ y)⁻¹ ∈ GaloisPoint.fixedSubgroup F (SeparableClosure F) G := by
    intro σ
    apply fixed_coordinate τ (GaloisPoint.conjugate F (SeparableClosure F) G σ) y _
      (isotropy_fixed T (hy.2 σ))
    dsimp only [τ]
    rw [T.action]
    exact DFunLike.congr_fun (G.affinePointsTarget_naturality T.α.asIso.hom
      (CommAlgCat.ofHom σ.toAlgHom)) y
  obtain ⟨z, hz⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (SeparableClosure F) G _).mpr hfix
  obtain ⟨b, rfl⟩ := (rationalCoeffEquiv F G).surjective z
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := T.rational
  refine ⟨b * a, ?_⟩
  change twistRationalMap F G b = y * (B.ad T.base y)⁻¹ at hz
  change B.left (twistRationalMap F G a) T.origin = T.base at ha
  rw [map_mul, B.mul_left, ha, hz, B.mul_left, TwistedSpace.conj, inv_inv, B.commute,
    B.right_eq_left_ad, map_inv]

private theorem action_coordinate (h : rationalPoints G) :
    (B.ad (B.left (twistRationalMap F G h) T.origin)).toMonoidHom =
      G.affinePointsTarget (T.β.asIso.hom ≫ (G.innerIso h).hom) A := by
  have hc : G.constantPoint h ((algSpec (CommRingCat.of F)).obj (Opposite.op A)) =
      twistRationalMap F G h := by
    apply Over.OverMorphism.ext
    change baseMap F (SeparableClosure F) ≫ h.left =
      baseMap F (SeparableClosure F) ≫ (rationalCoeffEquiv F G h).left
    rw [rationalCoeffEquiv_left]
  apply MonoidHom.ext
  intro x
  rw [B.ad_left, affinePointsTarget_apply, Grp.comp_hom_hom, ← Category.assoc,
    comp_innerIso_hom, hc]
  change twistRationalMap F G h * (B.ad T.origin).toMonoidHom x * _ = _
  rw [T.originAction, affinePointsTarget_apply]

private theorem integral_action [IsAffine G.X.left] (h : rationalPoints G)
    (hu : B.left (twistRationalMap F G h) T.origin ∈ T.unit) :
    ∃ f : M.Hom M (T.β.asIso.hom ≫ (G.innerIso h).hom), IsIso f.hom := by
  obtain ⟨_, ⟨a, ha, rfl⟩, he⟩ := hu
  have he' : twistRationalMap F G a = twistRationalMap F G h := (B.left_bijective T.origin).1 he
  have hah : a = h := (rationalCoeffEquiv F G).injective
    (GaloisPoint.extend_injective F (SeparableClosure F) G he')
  subst a
  obtain ⟨s, rfl⟩ := (M.mem_integralPoints h).mp ha
  obtain ⟨f, hf⟩ := T.extendsOrigin
  let g : M.Hom M (G.innerIso (M.integralPointMap s)).hom :=
    ⟨(M.group.innerIso s).hom, by rw [baseChange_innerIso_hom, innerIso_hom_comp]; rfl⟩
  refine ⟨f.comp g, ?_⟩
  change IsIso (f.hom ≫ (M.group.innerIso s).hom)
  infer_instance

end Descent

section Schemes

variable {K : Type u} [Field K] {G D H : GroupScheme (Spec (CommRingCat.of K))}
  {α δ : Aut G} {i : D ⟶ G} {j : H ⟶ G}

private theorem intertwine_of_points [IsAlgClosed K] (hG : IsConnectedReductive G)
    (e : G ≅ G) (h : ∀ x : rationalPoints G,
      rationalPoints.map δ.asIso.hom (rationalPoints.map e.hom x) =
        rationalPoints.map e.hom (rationalPoints.map α.asIso.hom x)) :
    e.hom ≫ δ.asIso.hom = α.asIso.hom ≫ e.hom := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ G.X.hom
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro x
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h x

private theorem neutral_lift [CharZero K] (hG : IsConnectedReductive G)
    (hi : IsConnectedFixed α i) (hj : IsConnectedFixed δ j) (c : G ⟶ G)
    (hc : c ≫ δ.asIso.hom = α.asIso.hom ≫ c) (d : rationalPoints D) :
    ∃ t : rationalPoints H,
      rationalPoints.map j t = rationalPoints.map c (rationalPoints.map i d) := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace D.X.left := hi.1
  -- The composite is a connected family of fixed points through the identity.
  have hfix : (i ≫ c) ≫ δ.asIso.hom = i ≫ c := by
    rw [Category.assoc, hc, ← Category.assoc, hi.comp_eq]
  have hfix' : (i ≫ c).hom.hom ≫ δ.asIso.hom.hom.hom = (i ≫ c).hom.hom := by
    rw [← Grp.comp_hom_hom, hfix]
  obtain ⟨t, ht⟩ := hj.exists_eq_of_connected (i ≫ c).hom.hom hfix'
    η[D.X] (IsMonHom.one_hom _) d
  refine ⟨t, ?_⟩
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using ht

private theorem neutral_iff [CharZero K] (hG : IsConnectedReductive G)
    (hi : IsConnectedFixed α i) (hj : IsConnectedFixed δ j) (e : G ≅ G)
    (he : e.hom ≫ δ.asIso.hom = α.asIso.hom ≫ e.hom) (x : rationalPoints G) :
    rationalPoints.map e.hom x ∈ (rationalPoints.map j).range ↔
      x ∈ (rationalPoints.map i).range := by
  constructor
  · rintro ⟨t, ht⟩
    have hinv : e.inv ≫ α.asIso.hom = δ.asIso.hom ≫ e.inv := by
      apply (cancel_epi e.hom).mp
      rw [Iso.hom_inv_id_assoc, ← Category.assoc, he, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    obtain ⟨d, hd⟩ := neutral_lift hG hj hi e.inv hinv t
    refine ⟨d, ?_⟩
    rw [hd, ht]
    change (rationalPoints.mapEquiv e).symm (rationalPoints.mapEquiv e x) = x
    exact MulEquiv.symm_apply_apply _ _
  · rintro ⟨d, rfl⟩
    exact neutral_lift hG hi hj e.hom he d

end Schemes

section Comparison

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G D H : GroupScheme (Spec (CommRingCat.of F))} {α δ : Aut G} {i : D ⟶ G} {j : H ⟶ G}

local notation "P" => GroupScheme.baseChange (baseMap F K)
local notation "A" => CommAlgCat.of F K

private theorem geometric_comparison [IsAlgClosed K] (hG : IsConnectedReductive G)
    (y : G.affinePoints A) (h : ∀ x : G.affinePoints A,
      G.affinePointsTarget δ.asIso.hom A (MulAut.conj y x) =
        MulAut.conj y (G.affinePointsTarget α.asIso.hom A x)) :
    ∃ e : baseChanged F K G ≅ baseChanged F K G,
      e.hom ≫ ((P).mapAut G δ).asIso.hom = ((P).mapAut G α).asIso.hom ≫ e.hom ∧
      ∀ x, baseChangeCoeffEquiv F K G (rationalPoints.map e.hom x) =
        MulAut.conj y (baseChangeCoeffEquiv F K G x) := by
  let E := baseChangeCoeffEquiv F K G
  let e := (baseChanged F K G).innerIso (E.symm y)
  have he (x) : E (rationalPoints.map e.hom x) = MulAut.conj y (E x) := by
    dsimp only [e]
    rw [rationalPoints_map_innerIso]
    change E (E.symm y * x * (E.symm y)⁻¹) = y * E x * y⁻¹
    rw [map_mul, map_mul, map_inv, E.apply_symm_apply]
  refine ⟨e, intertwine_of_points (hG.baseChange_fieldPoint _) e ?_, he⟩
  intro x
  apply E.injective
  change E (rationalPoints.map ((P).map δ.asIso.hom) (rationalPoints.map e.hom x)) =
    E (rationalPoints.map e.hom (rationalPoints.map ((P).map α.asIso.hom) x))
  rw [he (rationalPoints.map _ _)]
  dsimp only [E] at he ⊢
  rw [baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_map, he, h]

private theorem descend_power {m : ℕ} (hα : α ^ m = 1)
    (e : baseChanged F K G ≅ baseChanged F K G)
    (he : e.hom ≫ ((P).mapAut G δ).asIso.hom = ((P).mapAut G α).asIso.hom ≫ e.hom) :
    δ ^ m = 1 := by
  have hpow := CentralizerModelReduction.aut_pow_comm e.hom ((P).mapAut G α) ((P).mapAut G δ) he m
  rw [← map_pow, ← map_pow, hα, map_one] at hpow
  have hmap : (P).map (δ ^ m).asIso.hom = (P).map (𝟙 G) := by
    rw [(P).map_id]
    apply (cancel_epi e.hom).mp
    change e.hom ≫ (P).map (δ ^ m).asIso.hom = 𝟙 _ ≫ e.hom at hpow
    rw [Category.comp_id, hpow, Category.id_comp]
  -- Pullback along the field extension is faithful.
  have : Surjective (baseMap F K) := (fieldExtension_fpqc F K).1
  have : Flat (baseMap F K) := (fieldExtension_fpqc F K).2.1
  have : QuasiCompact (baseMap F K) := (fieldExtension_fpqc F K).2.2
  apply Aut.ext
  apply Iso.ext
  apply Grp.hom_ext
  apply (Over.pullback (baseMap F K)).map_injective
  exact congrArg (fun f => f.hom.hom) hmap

private theorem range_iff (x : rationalPoints (baseChanged F K G)) (i : D ⟶ G) :
    baseChangeCoeffEquiv F K G x ∈ (D.affinePointsTarget i A).range ↔
      x ∈ (rationalPoints.map ((P).map i)).range := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨d, rfl⟩ := (baseChangeCoeffEquiv F K D).surjective z
    exact ⟨d, (baseChangeCoeffEquiv F K G).injective ((baseChangeCoeffEquiv_map F K i d).trans hz)⟩
  · rintro ⟨d, rfl⟩
    exact ⟨baseChangeCoeffEquiv F K D d, (baseChangeCoeffEquiv_map F K i d).symm⟩

private theorem transported_range [CharZero K] (hG : IsConnectedReductive G)
    (hi : IsConnectedFixed α i) (hj : IsConnectedFixed δ j)
    (e : baseChanged F K G ≅ baseChanged F K G)
    (he : e.hom ≫ ((P).mapAut G δ).asIso.hom = ((P).mapAut G α).asIso.hom ≫ e.hom)
    (y : G.affinePoints A) (hy : ∀ x, baseChangeCoeffEquiv F K G (rationalPoints.map e.hom x) =
      MulAut.conj y (baseChangeCoeffEquiv F K G x)) :
    (H.affinePointsTarget j A).range =
      (D.affinePointsTarget i A).range.map (MulAut.conj y).toMonoidHom := by
  ext z
  obtain ⟨w, rfl⟩ := (MulAut.conj y).surjective z
  obtain ⟨x, rfl⟩ := (baseChangeCoeffEquiv F K G).surjective w
  have hm : MulAut.conj y (baseChangeCoeffEquiv F K G x) ∈
      (D.affinePointsTarget i A).range.map (MulAut.conj y).toMonoidHom ↔
        baseChangeCoeffEquiv F K G x ∈ (D.affinePointsTarget i A).range :=
    Subgroup.mem_map_iff_mem (MulAut.conj y).injective
  rw [hm, ← hy, range_iff, range_iff]
  exact neutral_iff (hG.baseChange_fieldPoint _) (hi.baseChange _) (hj.baseChange _) e he x

end Comparison

end TransportedTwist

open TransportedTwist

/-- A twist with defects in `I` descends in the origin chart. Conjugation transports
both the neutral fixed group on geometric points and its product with the fixed center. -/
theorem transportedTwist : TransportedTwistStatement.{u, v} := by
  intro F _ _ _ _ _ G hG M _
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  intro hb Γ A X B T y hy ξ
  obtain ⟨h, hh⟩ := rational_coordinate T y hy
  let δ := Aut.of (T.β.asIso ≪≫ G.innerIso h)
  have hδ : (B.ad ξ).toMonoidHom = G.affinePointsTarget δ.asIso.hom A := by
    change (B.ad (B.conj y⁻¹ T.base)).toMonoidHom = _
    rw [← hh]
    exact action_coordinate T h
  have hconj (x) : G.affinePointsTarget δ.asIso.hom A (MulAut.conj y x) =
      MulAut.conj y (G.affinePointsTarget T.α.asIso.hom A x) := by
    rw [← hδ, ← T.action]
    exact ad_conjugate B y x T.base
  obtain ⟨e, he, hept⟩ := geometric_comparison hG y hconj
  have hpow := descend_power T.power e he
  obtain ⟨hex, hfixed⟩ := primeToFixed F G hG hb δ T.m T.pos T.tame hpow
  refine ⟨⟨_, ⟨h, rfl⟩, hh⟩, δ, hpow, hδ, ?_, hex, ?_⟩
  · intro hu
    apply integral_action T h
    rw [hh]
    exact hu
  · intro H j hj
    obtain ⟨hjc, hH, _⟩ := hfixed H j hj
    have hr := transported_range hG T.neutral hj e he y hept
    refine ⟨hjc, hH, hr, ?_⟩
    rw [hr]
    exact isotropy_map (B.ad T.base).toMonoidHom (B.ad ξ).toMonoidHom (MulAut.conj y) T.N
      (fun x => ad_conjugate B y x T.base)

end Langlands.Endoscopy.Weighted
