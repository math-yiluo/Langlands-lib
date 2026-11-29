import Langlands.GroupScheme.AntiAffineQuotientExistenceProof
import Langlands.AlgebraicGeometry.FlatGlobalSectionsProduct
import Langlands.GroupScheme.CentralIsogeny.FiniteKernelQuotient
import Langlands.GroupScheme.FieldSeparatedProof
import Langlands.GroupScheme.SmoothFieldComponent
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Affineness of a group with a fixed point in a faithful partial action -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme

namespace FixedPointActionAffineness

variable {k : Type u} [Field k]

/-- The projection from the product of an anti-affine group with an affine scheme induces an
isomorphism on global functions. -/
theorem isIso_appTop_snd {K : GroupScheme (Spec (CommRingCat.of k))} (hK : IsAntiAffine K)
    [CompactSpace K.X.left] [QuasiSeparatedSpace K.X.left]
    (Y : Over (Spec (CommRingCat.of k))) [IsAffine Y.left] :
    IsIso (snd K.X Y).left.appTop := by
  have : IsIso K.X.hom.appTop := hK
  have hpb : IsPullback (pullback.fst K.X.hom Y.hom) (pullback.snd K.X.hom Y.hom)
      K.X.hom Y.hom := IsPullback.of_hasPullback _ _
  have hf : K.X.hom.appTop.hom.Flat := by
    exact RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have hpo := Langlands.AlgebraicGeometry.FlatGlobalSectionsProduct.isPushout_appTop hpb hf
  change IsIso (pullback.snd K.X.hom Y.hom).appTop
  exact hpo.isIso_inr_of_isIso

/-- Two morphisms from the product of an anti-affine group with an affine scheme to an affine
scheme agree once they agree on the unit section. -/
theorem eq_of_unit_comp_eq {K : GroupScheme (Spec (CommRingCat.of k))} (hK : IsAntiAffine K)
    [CompactSpace K.X.left] [QuasiSeparatedSpace K.X.left]
    {Y Z : Over (Spec (CommRingCat.of k))} [IsAffine Y.left] [IsAffine Z.left]
    (α β : K.X ⊗ Y ⟶ Z)
    (h : lift (toUnit Y ≫ η[K.X]) (𝟙 Y) ≫ α = lift (toUnit Y ≫ η[K.X]) (𝟙 Y) ≫ β) :
    α = β := by
  have := isIso_appTop_snd hK Y
  let σ : Y ⟶ K.X ⊗ Y := lift (toUnit Y ≫ η[K.X]) (𝟙 Y)
  have hσ : σ.left ≫ (snd K.X Y).left = 𝟙 Y.left :=
    congrArg (fun f => f.left) (lift_snd (toUnit Y ≫ η[K.X]) (𝟙 Y))
  have h1 : (snd K.X Y).left.appTop ≫ σ.left.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, hσ, Scheme.Hom.id_appTop]
  have : IsIso ((snd K.X Y).left.appTop ≫ σ.left.appTop) := by rw [h1]; infer_instance
  have : IsIso σ.left.appTop := IsIso.of_isIso_comp_left (snd K.X Y).left.appTop _
  have hl : σ.left ≫ α.left = σ.left ≫ β.left := congrArg (fun f => f.left) h
  apply Over.OverMorphism.ext
  apply ext_of_isAffine
  apply (cancel_mono σ.left.appTop).mp
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hl]

/-- Two morphisms from the spectrum of a Noetherian domain to an affine scheme agree when they
agree on every infinitesimal neighbourhood `Spec (R ⧸ I ^ (n + 1))` of a proper ideal `I`
(Krull's intersection theorem). -/
theorem eq_of_jets_eq {R : CommRingCat.{u}} [IsDomain R] [IsNoetherianRing R] (I : Ideal R)
    (hI : I ≠ ⊤) {U : Scheme.{u}} [IsAffine U] (φ₁ φ₂ : Spec R ⟶ U)
    (h : ∀ n : ℕ, Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1)))) ≫ φ₁ =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1)))) ≫ φ₂) : φ₁ = φ₂ := by
  apply ext_of_isAffine
  rw [← cancel_mono (Scheme.ΓSpecIso R).hom]
  ext a
  have hmem : ∀ n : ℕ, (φ₁.appTop ≫ (Scheme.ΓSpecIso R).hom) a -
      (φ₂.appTop ≫ (Scheme.ΓSpecIso R).hom) a ∈ I ^ (n + 1) := by
    intro n
    have h1 := congrArg (fun f => Scheme.Hom.appTop f ≫
      (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I ^ (n + 1)))).hom) (h n)
    simp only [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality] at h1
    have h2 := congrArg (fun f => f.hom a) h1
    have h3 : Ideal.Quotient.mk (I ^ (n + 1)) ((φ₁.appTop ≫ (Scheme.ΓSpecIso R).hom) a) =
        Ideal.Quotient.mk (I ^ (n + 1)) ((φ₂.appTop ≫ (Scheme.ΓSpecIso R).hom) a) := h2
    exact Ideal.Quotient.eq.mp h3
  have hinf : (φ₁.appTop ≫ (Scheme.ΓSpecIso R).hom) a -
      (φ₂.appTop ≫ (Scheme.ΓSpecIso R).hom) a ∈ ⨅ n : ℕ, I ^ n := by
    rw [Ideal.mem_iInf]
    intro n
    cases n with
    | zero => simp
    | succ n => exact hmem n
  have hb : (⨅ n : ℕ, I ^ n) = ⊥ := Ideal.iInf_pow_eq_bot_of_isDomain I hI
  rw [hb, Ideal.mem_bot] at hinf
  exact sub_eq_zero.mp hinf

/-- The section `h ↦ (h, y₀)` of the projection `K × Y → K` is surjective when the point
`y₀` of `Y` is surjective. -/
theorem surjective_lift_toUnit {K Y : Over (Spec (CommRingCat.of k))}
    (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y) [Surjective y₀.left] :
    Surjective (lift (𝟙 K) (toUnit K ≫ y₀)).left := by
  let s : K ⟶ K ⊗ Y := lift (𝟙 K) (toUnit K ≫ y₀)
  have hbig : IsPullback (pullback.fst K.hom Y.hom) (pullback.snd K.hom Y.hom) K.hom Y.hom :=
    IsPullback.of_hasPullback _ _
  have h1 : s.left ≫ pullback.fst K.hom Y.hom = 𝟙 K.left :=
    congrArg (fun f => f.left) (lift_fst (𝟙 K) (toUnit K ≫ y₀))
  have h2 : s.left ≫ pullback.snd K.hom Y.hom = K.hom ≫ y₀.left := by
    have := congrArg (fun f => f.left) (lift_snd (𝟙 K) (toUnit K ≫ y₀))
    simp only [Over.comp_left] at this
    change s.left ≫ pullback.snd K.hom Y.hom = _
    rw [show s.left ≫ pullback.snd K.hom Y.hom = (toUnit K).left ≫ y₀.left from this]
    rfl
  have hy : y₀.left ≫ Y.hom = 𝟙 _ := Over.w y₀
  have hout : IsPullback (s.left ≫ pullback.fst K.hom Y.hom) K.hom K.hom (y₀.left ≫ Y.hom) := by
    rw [h1, hy]
    exact IsPullback.of_id_fst
  have hsq := IsPullback.of_right hout h2 hbig
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip inferInstance

/-- A rational point of an anti-affine group acting through a partial action with fixed point
`x` acts trivially on every affine scheme `Y` with a surjective point over `x`. -/
theorem comp_action_eq_of_isAntiAffine {H : GroupScheme (Spec (CommRingCat.of k))}
    {X : Over (Spec (CommRingCat.of k))} {D : (H.X ⊗ X).left.Opens}
    (a : Over.mk (D.ι ≫ (H.X ⊗ X).hom) ⟶ X) (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    (b : H.X ⟶ Over.mk (D.ι ≫ (H.X ⊗ X).hom))
    (hbj : b ≫ Over.homMk D.ι rfl = lift (𝟙 H.X) (toUnit H.X ≫ x))
    (hba : b ≫ a = toUnit H.X ≫ x)
    (hunit : ∀ (T : Over (Spec (CommRingCat.of k))) (v : T ⟶ X)
      (w : T ⟶ Over.mk (D.ι ≫ (H.X ⊗ X).hom)),
      w ≫ Over.homMk D.ι rfl = lift (toUnit T ≫ η[H.X]) v → w ≫ a = v)
    {K : GroupScheme (Spec (CommRingCat.of k))} (hK : IsAntiAffine K)
    [CompactSpace K.X.left] [QuasiSeparatedSpace K.X.left] (jK : K ⟶ H)
    {Y : Over (Spec (CommRingCat.of k))} [IsAffine Y.left]
    (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y) [Surjective y₀.left]
    (ιY : Y ⟶ X) (hy : y₀ ≫ ιY = x) (U : X.left.Opens) [IsAffine U]
    (hxU : Set.range x.left ⊆ (U : Set X.left))
    (c : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ K.X)
    (u : Y ⟶ Over.mk (D.ι ≫ (H.X ⊗ X).hom))
    (hu : u ≫ Over.homMk D.ι rfl = lift (toUnit Y ≫ c ≫ jK.hom.hom) ιY) :
    u ≫ a = ιY := by
  let jD : Over.mk (D.ι ≫ (H.X ⊗ X).hom) ⟶ H.X ⊗ X := Over.homMk D.ι rfl
  have : Mono jD := Over.mono_of_mono_left _
  let A : K.X ⊗ Y ⟶ H.X ⊗ X := jK.hom.hom ⊗ₘ ιY
  let s : K.X ⟶ K.X ⊗ Y := lift (𝟙 K.X) (toUnit K.X ≫ y₀)
  have hsA : s ≫ A = jK.hom.hom ≫ b ≫ jD := by
    change s ≫ A = jK.hom.hom ≫ b ≫ Over.homMk D.ι rfl
    rw [hbj, lift_map, comp_lift, Category.id_comp, Category.comp_id, Category.assoc, hy,
      comp_toUnit_assoc]
  have hs : Surjective s.left := surjective_lift_toUnit y₀
  have hrange : Set.range A.left ⊆ (D : Set (H.X ⊗ X).left) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨h, rfl⟩ := s.left.surjective z
    have : A.left (s.left h) = D.ι ((jK.hom.hom ≫ b).left h) := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hsA]
      rfl
    rw [this]
    exact (Scheme.Opens.range_ι D) ▸ ⟨_, rfl⟩
  let L : K.X ⊗ Y ⟶ Over.mk (D.ι ≫ (H.X ⊗ X).hom) :=
    Over.homMk (IsOpenImmersion.lift D.ι A.left (by simpa [Scheme.Opens.range_ι] using hrange))
      (by
        change IsOpenImmersion.lift D.ι A.left _ ≫ D.ι ≫ (H.X ⊗ X).hom = _
        rw [IsOpenImmersion.lift_fac_assoc, Over.w A])
  have hL : L ≫ jD = A := Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have hsL : s ≫ L = jK.hom.hom ≫ b :=
    (cancel_mono jD).mp (by rw [Category.assoc, hL, hsA, Category.assoc])
  let α : K.X ⊗ Y ⟶ X := L ≫ a
  let β : K.X ⊗ Y ⟶ X := snd K.X Y ≫ ιY
  have hαs : s ≫ α = toUnit K.X ≫ x := by
    change s ≫ L ≫ a = _
    rw [← Category.assoc, hsL, Category.assoc, hba, ← Category.assoc, comp_toUnit]
  have hβs : s ≫ β = toUnit K.X ≫ x := by
    change s ≫ snd K.X Y ≫ ιY = _
    rw [← Category.assoc, lift_snd, Category.assoc, hy]
  have hrangeU : ∀ φ' : K.X ⊗ Y ⟶ X, s ≫ φ' = toUnit K.X ≫ x →
      Set.range φ'.left ⊆ (U : Set X.left) := by
    intro φ' hφ'
    rintro _ ⟨z, rfl⟩
    obtain ⟨h, rfl⟩ := s.left.surjective z
    have : φ'.left (s.left h) = x.left ((toUnit K.X).left h) := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hφ']
      rfl
    rw [this]
    exact hxU ⟨_, rfl⟩
  let Z : Over (Spec (CommRingCat.of k)) := Over.mk (U.ι ≫ X.hom)
  let jU : Z ⟶ X := Over.homMk U.ι rfl
  have : Mono jU := Over.mono_of_mono_left _
  have : IsAffine Z.left := inferInstanceAs (IsAffine U)
  let liftU : ∀ φ' : K.X ⊗ Y ⟶ X, Set.range φ'.left ⊆ (U : Set X.left) → (K.X ⊗ Y ⟶ Z) :=
    fun φ' hφ' => Over.homMk (IsOpenImmersion.lift U.ι φ'.left ((Scheme.Opens.range_ι U) ▸ hφ'))
      (by
        change IsOpenImmersion.lift U.ι φ'.left _ ≫ U.ι ≫ X.hom = _
        rw [IsOpenImmersion.lift_fac_assoc, Over.w φ'])
  have hliftU : ∀ φ' hφ', liftU φ' hφ' ≫ jU = φ' := fun φ' hφ' =>
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  let σ : Y ⟶ K.X ⊗ Y := lift (toUnit Y ≫ η[K.X]) (𝟙 Y)
  have hσβ : σ ≫ β = ιY := by
    change σ ≫ snd K.X Y ≫ ιY = ιY
    rw [← Category.assoc, lift_snd, Category.id_comp]
  have hσα : σ ≫ α = ιY := by
    change σ ≫ L ≫ a = ιY
    rw [← Category.assoc]
    apply hunit Y ιY (σ ≫ L)
    rw [Category.assoc]
    change σ ≫ L ≫ jD = _
    rw [hL, lift_map, Category.assoc, IsMonHom.one_hom, Category.id_comp]
  have key := eq_of_unit_comp_eq hK (liftU α (hrangeU α hαs)) (liftU β (hrangeU β hβs)) (by
    apply (cancel_mono jU).mp
    rw [Category.assoc, Category.assoc, hliftU α (hrangeU α hαs), hliftU β (hrangeU β hβs),
      hσα, hσβ])
  have hαβ : α = β := by
    rw [← hliftU α (hrangeU α hαs), ← hliftU β (hrangeU β hβs), key]
  let τ : Y ⟶ K.X ⊗ Y := lift (toUnit Y ≫ c) (𝟙 Y)
  have hτL : τ ≫ L = u := by
    apply (cancel_mono jD).mp
    rw [Category.assoc, hL]
    change _ = u ≫ Over.homMk D.ι rfl
    rw [hu, lift_map, Category.assoc, Category.id_comp]
  calc u ≫ a = τ ≫ α := by rw [← hτL, Category.assoc]
    _ = τ ≫ β := by rw [hαβ]
    _ = ιY := by
      change τ ≫ snd K.X Y ≫ ιY = ιY
      rw [← Category.assoc, lift_snd, Category.id_comp]

/-- Infinitesimal neighbourhoods of a rational point of an affine scheme over `k`: the
maximal ideal `m` of the point is proper, and each `Spec (Γ ⧸ m ^ (n + 1))` carries a surjective
rational point lying over the given one. -/
theorem exists_jets {T : Scheme.{u}} [IsAffine T] (t : T ⟶ Spec (CommRingCat.of k))
    (xT : Spec (CommRingCat.of k) ⟶ T) (hxt : xT ≫ t = 𝟙 _) :
    ∃ m : Ideal Γ(T, ⊤), m ≠ ⊤ ∧ ∀ n : ℕ,
      ∃ y : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of (Γ(T, ⊤) ⧸ m ^ (n + 1))),
        Surjective y ∧
        y ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (m ^ (n + 1)))) ≫ T.isoSpec.inv =
          xT := by
  let e : Γ(T, ⊤) →+* k := (xT.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom
  have he : Function.Surjective e := by
    intro z
    refine ⟨(((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ t.appTop).hom z), ?_⟩
    have h1 : t.appTop ≫ xT.appTop = 𝟙 _ := by
      rw [← Scheme.Hom.comp_appTop, hxt, Scheme.Hom.id_appTop]
    change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ t.appTop ≫ xT.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of k)).hom).hom z = z
    rw [reassoc_of% h1, Iso.inv_hom_id]
    rfl
  let m : Ideal Γ(T, ⊤) := RingHom.ker e
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective e he
  refine ⟨m, hm.ne_top, fun n => ?_⟩
  have hle : m ^ (n + 1) ≤ RingHom.ker e := Ideal.pow_le_self (Nat.succ_ne_zero n)
  let l : Γ(T, ⊤) ⧸ m ^ (n + 1) →+* k := Ideal.Quotient.lift (m ^ (n + 1)) e hle
  refine ⟨Spec.map (CommRingCat.ofHom l), ⟨fun z => ⟨IsLocalRing.closedPoint k, ?_⟩⟩, ?_⟩
  · -- the spectrum of `Γ ⧸ m ^ (n + 1)` has a single point
    apply PrimeSpectrum.ext
    have key : ∀ P : PrimeSpectrum (Γ(T, ⊤) ⧸ m ^ (n + 1)),
        P.asIdeal.comap (Ideal.Quotient.mk (m ^ (n + 1))) = m := by
      intro P
      have hP : (P.asIdeal.comap (Ideal.Quotient.mk (m ^ (n + 1)))).IsPrime :=
        Ideal.comap_isPrime _ _
      have hpow : m ^ (n + 1) ≤ P.asIdeal.comap (Ideal.Quotient.mk (m ^ (n + 1))) := by
        intro a ha
        simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact (hm.eq_of_le hP.ne_top (hP.le_of_pow_le hpow)).symm
    apply Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
    rw [key, key]
  · have hcomp : CommRingCat.ofHom (Ideal.Quotient.mk (m ^ (n + 1))) ≫ CommRingCat.ofHom l =
        xT.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of k)).hom := by
      ext a
      rfl
    rw [← Category.assoc, ← Spec.map_comp, hcomp, Spec.map_comp,
      ← Scheme.isoSpec_Spec_hom, Category.assoc, Scheme.isoSpec_hom_naturality_assoc,
      Iso.hom_inv_id, Category.comp_id]

/-- On an affine open `W` around a rational point `x` of an integral scheme locally of finite
type, a morphism to an affine open `U` which agrees with the inclusion of `W` on every jet
over `x` is the inclusion. -/
theorem eq_ι_of_jets {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left]
    [LocallyOfFiniteType X.hom] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    (W U : X.left.Opens) [IsAffine W] [IsAffine U] (hWU : W ≤ U)
    (hxW : Set.range x.left ⊆ (W : Set X.left)) (f : W.toScheme ⟶ X.left)
    (hf : Set.range f ⊆ (U : Set X.left))
    (h : ∀ (Y : Over (Spec (CommRingCat.of k))) [IsAffine Y.left]
      (y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y) [Surjective y₀.left]
      (ρ : Y.left ⟶ W.toScheme), ρ ≫ W.ι ≫ X.hom = Y.hom →
        y₀.left ≫ ρ ≫ W.ι = x.left → ρ ≫ f = ρ ≫ W.ι) :
    f = W.ι := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have hxW' : Set.range x.left ⊆ Set.range W.ι := (Scheme.Opens.range_ι W) ▸ hxW
  let xT : Spec (CommRingCat.of k) ⟶ W.toScheme := IsOpenImmersion.lift W.ι x.left hxW'
  have hxT : xT ≫ W.ι = x.left := IsOpenImmersion.lift_fac _ _ _
  have hxt : xT ≫ (W.ι ≫ X.hom) = 𝟙 _ := by
    rw [reassoc_of% hxT]
    exact Over.w x
  have : Nonempty W.toScheme := ⟨xT (IsLocalRing.closedPoint k)⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsNoetherianRing Γ(W.toScheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W.toScheme⟩
  obtain ⟨m, hm, hjets⟩ := exists_jets (W.ι ≫ X.hom) xT hxt
  have hWU' : Set.range W.ι ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]; exact hWU
  have hf' : Set.range f ⊆ Set.range U.ι := (Scheme.Opens.range_ι U) ▸ hf
  let φ₁ : Spec Γ(W.toScheme, ⊤) ⟶ U.toScheme :=
    W.toScheme.isoSpec.inv ≫ IsOpenImmersion.lift U.ι W.ι hWU'
  let φ₂ : Spec Γ(W.toScheme, ⊤) ⟶ U.toScheme :=
    W.toScheme.isoSpec.inv ≫ IsOpenImmersion.lift U.ι f hf'
  have key : φ₂ = φ₁ := by
    apply eq_of_jets_eq m hm
    intro n
    obtain ⟨y, hy, hyx⟩ := hjets n
    let ρ : Spec (CommRingCat.of (Γ(W.toScheme, ⊤) ⧸ m ^ (n + 1))) ⟶ W.toScheme :=
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (m ^ (n + 1)))) ≫ W.toScheme.isoSpec.inv
    let Y : Over (Spec (CommRingCat.of k)) := Over.mk (ρ ≫ W.ι ≫ X.hom)
    let y₀ : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Y := Over.homMk y (by
      change y ≫ ρ ≫ W.ι ≫ X.hom = 𝟙 _
      rw [← Category.assoc y, hyx]
      exact hxt)
    have : Surjective y₀.left := hy
    have : IsAffine Y.left := inferInstanceAs (IsAffine (Spec _))
    have hρ := h Y y₀ ρ rfl (by change y ≫ ρ ≫ W.ι = x.left; rw [← Category.assoc y, hyx, hxT])
    apply (cancel_mono U.ι).mp
    simp only [φ₁, φ₂, Category.assoc, IsOpenImmersion.lift_fac]
    exact hρ
  have hfin := congrArg (fun φ => W.toScheme.isoSpec.hom ≫ φ ≫ U.ι) key
  simpa [φ₁, φ₂] using hfin

/-- A rational point of an anti-affine group, acting through the partial action, is the
identity of `H` when the action is faithful near the fixed point `x`. -/
theorem comp_eq_one_of_isAntiAffine {H : GroupScheme (Spec (CommRingCat.of k))}
    {X : Over (Spec (CommRingCat.of k))} [IsIntegral X.left] [LocallyOfFiniteType X.hom]
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) {D : (H.X ⊗ X).left.Opens}
    (a : Over.mk (D.ι ≫ (H.X ⊗ X).hom) ⟶ X)
    (b : H.X ⟶ Over.mk (D.ι ≫ (H.X ⊗ X).hom))
    (hbj : b ≫ Over.homMk D.ι rfl = lift (𝟙 H.X) (toUnit H.X ≫ x))
    (hba : b ≫ a = toUnit H.X ≫ x)
    (hunit : ∀ (T : Over (Spec (CommRingCat.of k))) (v : T ⟶ X)
      (w : T ⟶ Over.mk (D.ι ≫ (H.X ⊗ X).hom)),
      w ≫ Over.homMk D.ι rfl = lift (toUnit T ≫ η[H.X]) v → w ≫ a = v)
    (hfaith : ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ H.X) (V : X.left.Opens),
      Set.range x.left ⊆ (V : Set X.left) →
      ∀ w : Over.mk (V.ι ≫ X.hom) ⟶ Over.mk (D.ι ≫ (H.X ⊗ X).hom),
        w ≫ Over.homMk D.ι rfl =
            lift (toUnit _ ≫ g) (Over.homMk V.ι rfl : Over.mk (V.ι ≫ X.hom) ⟶ X) →
          w ≫ a = (Over.homMk V.ι rfl : Over.mk (V.ι ≫ X.hom) ⟶ X) → g = 1)
    {K : GroupScheme (Spec (CommRingCat.of k))} (hK : IsAntiAffine K)
    [CompactSpace K.X.left] [QuasiSeparatedSpace K.X.left] (jK : K ⟶ H)
    (c : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ K.X) :
    c ≫ jK.hom.hom = 1 := by
  set g := c ≫ jK.hom.hom with hg
  let jD : Over.mk (D.ι ≫ (H.X ⊗ X).hom) ⟶ H.X ⊗ X := Over.homMk D.ι rfl
  have : Mono jD := Over.mono_of_mono_left _
  have htu : toUnit (𝟙_ (Over (Spec (CommRingCat.of k)))) = 𝟙 _ := toUnit_unique _ _
  have hι : ∀ {Z : Scheme.{u}} (V : Z.Opens) (q : V.toScheme), V.ι q ∈ V := fun V q => by
    have : V.ι q ∈ Set.range V.ι := ⟨q, rfl⟩
    rwa [Scheme.Opens.range_ι] at this
  have hpt : ∀ z : (𝟙_ (Over (Spec (CommRingCat.of k)))).left, z = IsLocalRing.closedPoint k :=
    fun (z : PrimeSpectrum k) => PrimeSpectrum.ext
      ((Ideal.eq_bot_of_prime z.asIdeal).trans (Ideal.eq_bot_of_prime _).symm)
  let ιg : X ⟶ H.X ⊗ X := lift (toUnit X ≫ g) (𝟙 X)
  let V₀ : X.left.Opens := ιg.left ⁻¹ᵁ D
  have hxι : x ≫ ιg = g ≫ b ≫ jD := by
    change x ≫ ιg = g ≫ b ≫ Over.homMk D.ι rfl
    rw [hbj]
    simp only [ιg, comp_lift, comp_toUnit_assoc, Category.comp_id, htu, Category.id_comp]
  have hmemV₀ : ∀ q : X.left, ιg.left q ∈ D → q ∈ V₀ := fun q hq => hq
  have hV₀mem : ∀ q : X.left, q ∈ V₀ → ιg.left q ∈ D := fun q hq => hq
  have hxV₀ : Set.range x.left ⊆ (V₀ : Set X.left) := by
    rintro _ ⟨z, rfl⟩
    apply hmemV₀
    have : ιg.left (x.left z) = D.ι ((g ≫ b).left z) := by
      rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hxι]
      rfl
    rw [this]
    exact hι D _
  have hrV₀ : Set.range (V₀.ι ≫ ιg.left) ⊆ Set.range D.ι := by
    rintro _ ⟨q, rfl⟩
    have hq : V₀.ι q ∈ V₀ := hι V₀ q
    have hD : ιg.left (V₀.ι q) ∈ (D : Set (H.X ⊗ X).left) := hV₀mem _ hq
    rw [← Scheme.Opens.range_ι] at hD
    exact hD
  let lV : Over.mk (V₀.ι ≫ X.hom) ⟶ Over.mk (D.ι ≫ (H.X ⊗ X).hom) :=
    Over.homMk (IsOpenImmersion.lift D.ι (V₀.ι ≫ ιg.left) hrV₀) (by
      change IsOpenImmersion.lift D.ι (V₀.ι ≫ ιg.left) hrV₀ ≫ D.ι ≫ (H.X ⊗ X).hom = _
      rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w ιg]
      rfl)
  have hlV : lV ≫ jD = (Over.homMk V₀.ι rfl : Over.mk (V₀.ι ≫ X.hom) ⟶ X) ≫ ιg :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  let αV : V₀.toScheme ⟶ X.left := (lV ≫ a).left
  have hxV₀' : Set.range x.left ⊆ Set.range V₀.ι := (Scheme.Opens.range_ι V₀) ▸ hxV₀
  let xV : Spec (CommRingCat.of k) ⟶ V₀.toScheme := IsOpenImmersion.lift V₀.ι x.left hxV₀'
  have hxV : xV ≫ V₀.ι = x.left := IsOpenImmersion.lift_fac _ _ _
  let xV' : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ Over.mk (V₀.ι ≫ X.hom) :=
    Over.homMk xV (by
      change xV ≫ V₀.ι ≫ X.hom = 𝟙 _
      rw [reassoc_of% hxV]
      exact Over.w x)
  have hxV'' : xV' ≫ (Over.homMk V₀.ι rfl : Over.mk (V₀.ι ≫ X.hom) ⟶ X) = x :=
    Over.OverMorphism.ext hxV
  have hxlV : xV' ≫ lV = g ≫ b := by
    apply (cancel_mono jD).mp
    rw [Category.assoc, hlV, reassoc_of% hxV'', hxι, Category.assoc]
    rfl
  have hxα : xV ≫ αV = x.left := by
    have : xV' ≫ lV ≫ a = x := by
      rw [reassoc_of% hxlV, hba, comp_toUnit_assoc, htu, Category.id_comp]
    exact congrArg (fun f => f.left) this
  let p : X.left := x.left (IsLocalRing.closedPoint k)
  obtain ⟨_, ⟨(U : X.left.Opens), hU, rfl⟩, hpU, -⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
  have : IsAffine U := hU
  let O : X.left.Opens := ⟨V₀.ι '' (αV ⁻¹' (U : Set X.left)),
    V₀.ι.isOpenEmbedding.isOpenMap _ (U.isOpen.preimage αV.continuous)⟩
  have hpO : p ∈ O := by
    refine ⟨xV (IsLocalRing.closedPoint k), ?_, ?_⟩
    · change αV (xV (IsLocalRing.closedPoint k)) ∈ U
      rw [← Scheme.Hom.comp_apply, hxα]
      exact hpU
    · rw [← Scheme.Hom.comp_apply, hxV]
      rfl
  obtain ⟨_, ⟨(W : X.left.Opens), hW, rfl⟩, hpW, hWOU⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open
      (show p ∈ ((O ⊓ U : X.left.Opens) : Set X.left) from ⟨hpO, hpU⟩) (O ⊓ U).isOpen
  have : IsAffine W := hW
  have hWU : W ≤ U := fun q hq => (hWOU hq).2
  have hWV₀ : W ≤ V₀ := by
    intro q hq
    obtain ⟨q', -, rfl⟩ := (hWOU hq).1
    exact hι V₀ q'
  have hxW : Set.range x.left ⊆ (W : Set X.left) := by
    rintro _ ⟨z, rfl⟩
    rwa [hpt z]
  let iWV : W.toScheme ⟶ V₀.toScheme := X.left.homOfLE hWV₀
  have hiWV : iWV ≫ V₀.ι = W.ι := X.left.homOfLE_ι hWV₀
  let iWV' : Over.mk (W.ι ≫ X.hom) ⟶ Over.mk (V₀.ι ≫ X.hom) :=
    Over.homMk iWV (by change iWV ≫ V₀.ι ≫ X.hom = _; rw [reassoc_of% hiWV]; rfl)
  have hiWV' : iWV' ≫ (Over.homMk V₀.ι rfl : Over.mk (V₀.ι ≫ X.hom) ⟶ X) =
      (Over.homMk W.ι rfl : Over.mk (W.ι ≫ X.hom) ⟶ X) := Over.OverMorphism.ext hiWV
  let w := iWV' ≫ lV
  have hw1 : w ≫ jD = lift (toUnit _ ≫ g) (Over.homMk W.ι rfl : Over.mk (W.ι ≫ X.hom) ⟶ X) := by
    change (iWV' ≫ lV) ≫ jD = _
    rw [Category.assoc, hlV, reassoc_of% hiWV', comp_lift, comp_toUnit_assoc, Category.comp_id]
  have hw2 : w ≫ a = (Over.homMk W.ι rfl : Over.mk (W.ι ≫ X.hom) ⟶ X) := by
    apply Over.OverMorphism.ext
    change iWV ≫ αV = W.ι
    refine eq_ι_of_jets x W U hWU hxW (iWV ≫ αV) ?_ ?_
    · rintro _ ⟨q, rfl⟩
      obtain ⟨q', hq'U, hq'⟩ := (hWOU (hι W q)).1
      have : q' = iWV q := by
        apply V₀.ι.isOpenEmbedding.injective
        rw [hq', ← Scheme.Hom.comp_apply, hiWV]
      rw [Scheme.Hom.comp_apply, ← this]
      exact hq'U
    · intro Y _ y₀ _ ρ hρY hρ
      let ιY : Y ⟶ X := Over.homMk (ρ ≫ W.ι) (by rw [Category.assoc]; exact hρY)
      let ρ' : Y ⟶ Over.mk (W.ι ≫ X.hom) := Over.homMk ρ hρY
      have hρ' : ρ' ≫ (Over.homMk W.ι rfl : Over.mk (W.ι ≫ X.hom) ⟶ X) = ιY :=
        Over.OverMorphism.ext rfl
      have hy : y₀ ≫ ιY = x := Over.OverMorphism.ext hρ
      have := comp_action_eq_of_isAntiAffine a x b hbj hba hunit hK jK y₀ ιY hy U
        (hxW.trans hWU) c (ρ' ≫ w) (by
          rw [Category.assoc, hw1, comp_lift, comp_toUnit_assoc, hρ'])
      have hl := congrArg (fun f => f.left) this
      exact hl
  exact hfaith g W hxW w hw1 hw2

end FixedPointActionAffineness

/-- A smooth connected group over an algebraically closed field acting by a partial action on
an integral scheme, with a rational fixed point near which the action is faithful, is affine. -/
def FixedPointActionAffinenessStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (H : GroupScheme (Spec (CommRingCat.of k))) (X : Over (Spec (CommRingCat.of k))),
    Smooth H.X.hom → QuasiCompact H.X.hom → ConnectedSpace H.X.left →
    IsIntegral X.left → LocallyOfFiniteType X.hom → IsSeparated X.hom →
    ∀ (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (D : (H.X ⊗ X).left.Opens)
      (a : Over.mk (D.ι ≫ (H.X ⊗ X).hom) ⟶ X),
      -- the domain contains every pair `(h, x)`, which is sent to `x`
      (∃ b : H.X ⟶ Over.mk (D.ι ≫ (H.X ⊗ X).hom),
        b ≫ Over.homMk D.ι rfl = lift (𝟙 H.X) (toUnit H.X ≫ x) ∧
          b ≫ a = toUnit H.X ≫ x) →
      -- the identity acts trivially wherever the action is defined
      (∀ (T : Over (Spec (CommRingCat.of k))) (v : T ⟶ X)
        (w : T ⟶ Over.mk (D.ι ≫ (H.X ⊗ X).hom)),
        w ≫ Over.homMk D.ι rfl = lift (toUnit T ≫ η[H.X]) v → w ≫ a = v) →
      -- a rational point acting trivially on a neighbourhood of `x` is the identity
      (∀ (g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ H.X) (V : X.left.Opens),
        Set.range x.left ⊆ (V : Set X.left) →
        ∀ w : Over.mk (V.ι ≫ X.hom) ⟶ Over.mk (D.ι ≫ (H.X ⊗ X).hom),
          w ≫ Over.homMk D.ι rfl =
              lift (toUnit _ ≫ g) (Over.homMk V.ι rfl : Over.mk (V.ι ≫ X.hom) ⟶ X) →
            w ≫ a = (Over.homMk V.ι rfl : Over.mk (V.ι ≫ X.hom) ⟶ X) → g = 1) →
      IsAffineHom H.X.hom

/-- A smooth connected group with a rational fixed point in a partial action that is faithful
near the fixed point is affine. -/
theorem fixedPointActionAffineness : FixedPointActionAffinenessStatement.{u} := by
  classical
  intro k _ _ H X hHs hHqc hHc hXi hXl hXs x D a hb hunit hfaith
  obtain ⟨b, hbj, hba⟩ := hb
  obtain ⟨Dq⟩ := antiAffineQuotientExistence k H hHs hHc
  let K := kernel Dq.projection
  let j := kernelι Dq.projection
  have : Smooth K.X.hom := Dq.smooth_kernel
  have : ConnectedSpace K.X.left := Dq.connectedSpace_kernel
  have : QuasiCompact K.X.hom := quasiCompact_of_smooth_connected K
  have : IsSeparated K.X.hom := fieldSeparated k K
  have : CompactSpace K.X.left := QuasiCompact.compactSpace_of_compactSpace K.X.hom
  have : QuasiSeparatedSpace K.X.left := quasiSeparatedSpace_of_quasiSeparated K.X.hom
  have : IsReduced K.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ K.X.hom
  have : JacobsonSpace K.X.left := LocallyOfFiniteType.jacobsonSpace K.X.hom
  have hone (c : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ K.X) : c = 1 := by
    apply (cancel_mono j.hom.hom).mp
    rw [FixedPointActionAffineness.comp_eq_one_of_isAntiAffine x a b hbj hba hunit hfaith
      Dq.antiAffine_kernel j c, MonObj.one_comp]
  have hclosed (y : K.X.left) (hy : IsClosed ({y} : Set K.X.left)) :
      y ∈ Set.range η[K.X].left := by
    let c : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ K.X :=
      Over.homMk (pointOfClosedPoint K.X.hom y hy) (by simp)
    let z : (Spec (CommRingCat.of k) : Scheme.{u}) := IsLocalRing.closedPoint k
    refine ⟨z, ?_⟩
    calc
      η[K.X].left z = pointOfClosedPoint K.X.hom y hy z :=
        (congrArg (fun e => e.left z) (hone c)).symm
      _ = y := pointOfClosedPoint_apply K.X.hom y hy z
  have : IsClosedImmersion η[K.X].left := unit_isClosedImmersion_of_subsingleton K
  have : Surjective η[K.X].left := by
    constructor
    intro y
    by_contra hy
    obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints
      (show (Set.range η[K.X].left)ᶜ.Nonempty from ⟨y, hy⟩)
      η[K.X].left.isClosedEmbedding.isClosed_range.isOpen_compl.isLocallyClosed
    exact hz (hclosed z hzc)
  have : IsIso η[K.X].left := isIso_of_isClosedImmersion_of_surjective _
  have : IsIso K.X.hom := isIso_of_hom_comp_eq_id η[K.X].left η[K.X].w
  have : IsFinite (kernel Dq.projection).X.hom := inferInstanceAs (IsFinite K.X.hom)
  have : IsAffine Dq.group.X.left := Dq.isAffinization.isAffine
  have : Smooth Dq.projection.hom.hom.left := Dq.smooth_projection
  have : Surjective Dq.projection.hom.hom.left := Dq.surjective_projection
  have : QuasiCompact Dq.projection.hom.hom.left := Dq.quasiCompact_projection
  have : IsFinite Dq.projection.hom.hom.left := isFinite_of_finite_kernel Dq.projection
  rw [← Over.w Dq.projection.hom.hom]
  infer_instance

end Langlands.GroupScheme
