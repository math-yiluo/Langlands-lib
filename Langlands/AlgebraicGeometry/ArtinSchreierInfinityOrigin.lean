import Langlands.AlgebraicGeometry.ArtinSchreierInfinityKernel
import WeilConjectures.SixFunctors.OpenClosed.Vanishing

/-!
# The Artin–Schreier kernel near infinity: translation

Let `k` be a finite field, `Y₀` a scheme over `k`, `z` a function on `Y₀` and `F = j_! ℒ_ψ(x / z)`
the sheaf of `Langlands.AlgebraicGeometry.ArtinSchreierInfinityKernel` on `𝔸¹_{Y₀}`. For a
constant `a ∈ k`, the translation `τ_a : x ↦ x + a` changes `F` into `j_! ℒ_ψ((x + a) / z)`.
Over `z ≠ 0` this is the twist by the Artin–Schreier sheaf of `a / z` from the base. On a
test scheme lying over an algebraically closed base point with `z ≠ 0`, that twist is
constant. On a test scheme lying over `z = 0`, both extensions pull back to zero. This
identifies the two restrictions used for comparing
their vanishing cycles (N. Katz and G. Laumon, *Transformation de Fourier et majoration de
sommes exponentielles*, Publ. Math. IHÉS 62 (1985), proof of Théorème (2.4.1)).
-/

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Langlands.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Etale

section Sheaves

variable {T : Type (u + 1)} [CommRing T]

/-- The pullbacks along equal morphisms are isomorphic. -/
def upperStarIsoOfEq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (f)^*[ModuleCat.{u + 1} T].obj F ≅ (g)^*[ModuleCat.{u + 1} T].obj F :=
  eqToIso (by rw [h])

/-- The restriction of an extension by zero along a morphism factoring through the open. -/
def upperStarLowerShriekIsoOfFactor {U W Z : Scheme.{u}} (j : U ⟶ Z) [IsOpenImmersion j]
    (g : W ⟶ U) (g' : W ⟶ Z) (hg : g' = g ≫ j)
    (A : Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} T)) :
    (g')^*[ModuleCat.{u + 1} T].obj ((j)_!open[ModuleCat.{u + 1} T].obj A) ≅
      (g)^*[ModuleCat.{u + 1} T].obj A :=
  haveI : IsIso ((openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} T) j).unit.app
      A) := inferInstance
  (Etale.upperStarComp (ModuleCat.{u + 1} T) g j g' hg).app _ ≪≫
    (g)^*[ModuleCat.{u + 1} T].mapIso
      (asIso ((openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} T) j).unit.app
        A)).symm

end Sheaves

section ArtinSchreier

variable {k : Type u} [Field k] [Fintype k] {T : Type (u + 1)} [CommRing T]
  [Invertible (Fintype.card k : T)]

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

/-- **The Artin–Schreier sheaf is trivial at a geometric point**: over the spectrum of an
algebraically closed field every function is a value of `x ↦ x ^ q - x`, so the pullback of
`ℒ_ψ` is the constant sheaf. -/
lemma nonempty_iso_upperStar_artinSchreierSheaf_of_isAlgClosed (ψ : AddChar k T)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ 𝔸¹[k]) :
    Nonempty ((y)^*[ModuleCat.{u + 1} T].obj (artinSchreierSheaf ψ) ≅ 𝟙_ _) := by
  obtain ⟨t, ht⟩ := AffineSpace.exists_comp_artinSchreierMap_eq k y
  exact ⟨(Etale.upperStarComp (ModuleCat.{u + 1} T) t _ y ht.symm).app _ ≪≫
    (t)^*[ModuleCat.{u + 1} T].mapIso (artinSchreierSheafUpperStarIso ψ) ≪≫
    (Functor.Monoidal.εIso (t)^*[ModuleCat.{u + 1} T]).symm⟩

end ArtinSchreier

section Translation

variable {k : Type u} [Field k] [Fintype k] {Y₀ : Scheme.{u}} (c : Y₀ ⟶ Spec (.of k))
  (z : Γ(Y₀, ⊤))

/-- The affine line `𝔸¹_k` over a field `k`. -/
local notation "𝔸¹[" k "]" => 𝔸(PUnit; Spec (CommRingCat.of k))

/-- The translation `τ_a : x ↦ x + a` of `𝔸¹_{Y₀}` by a constant `a ∈ k`. -/
def infinityKernelTranslation (a : k) : 𝔸(PUnit.{u + 1}; Y₀) ⟶ 𝔸(PUnit.{u + 1}; Y₀) :=
  AffineSpace.translation fun _ ↦ constantsHom k c a

omit [Fintype k] in
@[reassoc (attr := simp)]
lemma infinityKernelTranslation_over (a : k) :
    infinityKernelTranslation c a ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ = 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ :=
  AffineSpace.translation_over _

omit [Fintype k] in
lemma comp_infinityKernelTranslation_appTop {T' : Scheme.{u}} (g : T' ⟶ 𝔸(PUnit.{u + 1}; Y₀))
    (a : k) :
    (g ≫ infinityKernelTranslation c a).appTop (relCoord Y₀) =
      g.appTop (relCoord Y₀) + constantsHom k (g ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c) a := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, infinityKernelTranslation,
    AffineSpace.translation_appTop_coord, map_add, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, appTop_constantsHom, Category.assoc]

omit [Fintype k] in
lemma infinityKernelTranslation_comp_neg (a : k) :
    infinityKernelTranslation c a ≫ infinityKernelTranslation c (-a) = 𝟙 _ := by
  rw [infinityKernelTranslation, infinityKernelTranslation, ← AffineSpace.translation_add]
  convert AffineSpace.translation_zero (n := PUnit.{u + 1}) (S := Y₀)
  funext
  simp

instance (a : k) : IsIso (infinityKernelTranslation c a) :=
  ⟨⟨infinityKernelTranslation c (-a), infinityKernelTranslation_comp_neg c a,
    by simpa using infinityKernelTranslation_comp_neg c (-a)⟩⟩

variable {T : Type (u + 1)} [CommRing T] [Invertible (Fintype.card k : T)]

/-- **Translation invariance at geometric points.** Let `h : V' ⟶ 𝔸¹_{Y₀}` be a morphism whose
composite with the projection to `Y₀` factors through the spectrum of an algebraically closed
field. Then the restrictions along `h` of `F = j_! ℒ_ψ(x / z)` and of its translate by `a ∈ k`
are isomorphic. -/
theorem nonempty_iso_upperStar_infinityKernelSheaf_translation (ψ : AddChar k T) (a : k)
    {V' : Scheme.{u}} (h : V' ⟶ 𝔸(PUnit.{u + 1}; Y₀)) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (σ : V' ⟶ Spec (.of Ω)) (s : Spec (.of Ω) ⟶ Y₀)
    (hσ : h ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ = σ ≫ s) :
    Nonempty ((h)^*[ModuleCat.{u + 1} T].obj (infinityKernelSheaf c z ψ) ≅
      (h ≫ infinityKernelTranslation c a)^*[ModuleCat.{u + 1} T].obj
        (infinityKernelSheaf c z ψ)) := by
  have hF : IsField Γ(Spec (.of Ω), ⊤) := Scheme.isField_Γ_Spec (Field.toIsField Ω)
  have hτσ : (h ≫ infinityKernelTranslation c a) ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ = σ ≫ s := by
    rw [Category.assoc, infinityKernelTranslation_over, hσ]
  have hzg (g : V' ⟶ 𝔸(PUnit.{u + 1}; Y₀)) (hg : g ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ = σ ≫ s) :
      g.appTop (relPull z) = σ.appTop (s.appTop z) := by
    rw [appTop_relPull, hg, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  by_cases hz : s.appTop z = 0
  · have hdisj (g : V' ⟶ 𝔸(PUnit.{u + 1}; Y₀)) (hg : g ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ = σ ≫ s) :
        Disjoint (Set.range (infinityKernelOpen z).ι.base) (Set.range g.base) := by
      rw [Set.disjoint_right]
      rintro _ ⟨v, rfl⟩ hv
      rw [Scheme.Opens.range_ι] at hv
      have hmem : v ∈ g ⁻¹ᵁ infinityKernelOpen z := hv
      rw [infinityKernelOpen, Scheme.preimage_basicOpen_top, hzg g hg, hz, map_zero,
        Scheme.basicOpen_zero] at hmem
      simp at hmem
    exact ⟨(Etale.isZero_upperStar_openImmersionLowerShriek_of_disjoint_range
      (ModuleCat.{u + 1} T) (infinityKernelOpen z).ι h (hdisj h hσ) _).iso
      (Etale.isZero_upperStar_openImmersionLowerShriek_of_disjoint_range
        (ModuleCat.{u + 1} T) (infinityKernelOpen z).ι _ (hdisj _ hτσ) _)⟩
  · have hzu : IsUnit (s.appTop z) := by
      let := hF.toField
      exact Ne.isUnit hz
    have hunit (g : V' ⟶ 𝔸(PUnit.{u + 1}; Y₀)) (hg : g ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ = σ ≫ s) :
        IsUnit (g.appTop (relPull z)) := by
      rw [hzg g hg]
      exact hzu.map σ.appTop.hom
    obtain ⟨h₁, hι₁⟩ : ∃ h₁ : V' ⟶ (infinityKernelOpen z).toScheme,
        h₁ ≫ (infinityKernelOpen z).ι = h := ⟨_, basicOpenLift_ι _ _ (hunit h hσ)⟩
    obtain ⟨h₂, hι₂⟩ : ∃ h₂ : V' ⟶ (infinityKernelOpen z).toScheme,
        h₂ ≫ (infinityKernelOpen z).ι = h ≫ infinityKernelTranslation c a :=
      ⟨_, basicOpenLift_ι _ _ (hunit _ hτσ)⟩
    let _ : V'.Over (Spec (.of k)) := ⟨h ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c⟩
    have hstr : V' ↘ Spec (.of k) = h ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c := rfl
    let f := (h₁ ≫ infinityKernelPoint c z).appTop (lineCoord k)
    let b : Γ(Spec (.of Ω), ⊤) := constantsHom k (s ≫ c) a * Ring.inverse (s.appTop z)
    let g₀ := σ.appTop b
    have hzh : (h ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z = σ.appTop (s.appTop z) := by
      rw [hσ, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have hzhu : IsUnit ((h ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z) := by
      rw [hzh]
      exact hzu.map σ.appTop.hom
    have e₁ : h₁ ≫ infinityKernelPoint c z =
        AffineSpace.homOfVector (V' ↘ Spec (.of k)) fun _ ↦ f := by
      refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
      · rw [AffineSpace.homOfVector_over, Category.assoc, infinityKernelPoint_over,
          reassoc_of% hι₁, hstr]
      · rw [AffineSpace.homOfVector_appTop_coord]
    have e₂ : h₂ ≫ infinityKernelPoint c z =
        AffineSpace.homOfVector (V' ↘ Spec (.of k)) fun _ ↦ f + g₀ := by
      refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
      · rw [AffineSpace.homOfVector_over, Category.assoc, infinityKernelPoint_over,
          reassoc_of% hι₂, infinityKernelTranslation_over_assoc, hstr]
      · rw [AffineSpace.homOfVector_appTop_coord]
        have h1 := comp_infinityKernelPoint_appTop_mul c z h₁
        have h2 := comp_infinityKernelPoint_appTop_mul c z h₂
        rw [reassoc_of% hι₁, hι₁] at h1
        rw [reassoc_of% hι₂, hι₂, infinityKernelTranslation_over,
          comp_infinityKernelTranslation_appTop] at h2
        have hah : constantsHom k (h ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c) a =
            σ.appTop (constantsHom k (s ≫ c) a) := by
          rw [appTop_constantsHom, ← Category.assoc, hσ, Category.assoc]
        have hg₀ : g₀ * (h ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀).appTop z =
            constantsHom k (h ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ ≫ c) a := by
          rw [hzh, hah, ← map_mul, mul_assoc, Ring.inverse_mul_cancel _ hzu, mul_one]
        refine hzhu.mul_right_cancel ?_
        rw [h2, add_mul, h1, hg₀]
    have e₃ : (AffineSpace.homOfVector (V' ↘ Spec (.of k)) fun _ : PUnit.{u + 1} ↦ g₀) =
        σ ≫ AffineSpace.homOfVector (s ≫ c) fun _ : PUnit.{u + 1} ↦ b := by
      refine AffineSpace.hom_ext ?_ fun ⟨⟩ ↦ ?_
      · rw [AffineSpace.homOfVector_over, Category.assoc, AffineSpace.homOfVector_over, hstr,
          ← Category.assoc, hσ, Category.assoc]
      · rw [AffineSpace.homOfVector_appTop_coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          AffineSpace.homOfVector_appTop_coord]
    let A := infinityKernelLisse c z ψ
    let I₁ : (h)^*[ModuleCat.{u + 1} T].obj (infinityKernelSheaf c z ψ) ≅
        artinSchreierSheafOf V' ψ f :=
      upperStarLowerShriekIsoOfFactor _ h₁ h hι₁.symm A ≪≫
        ((Etale.upperStarComp (ModuleCat.{u + 1} T) h₁ (infinityKernelPoint c z)).app _).symm ≪≫
        upperStarIsoOfEq e₁ _
    let I₂ : (h ≫ infinityKernelTranslation c a)^*[ModuleCat.{u + 1} T].obj
        (infinityKernelSheaf c z ψ) ≅ artinSchreierSheafOf V' ψ (f + g₀) :=
      upperStarLowerShriekIsoOfFactor _ h₂ _ hι₂.symm A ≪≫
        ((Etale.upperStarComp (ModuleCat.{u + 1} T) h₂ (infinityKernelPoint c z)).app _).symm ≪≫
        upperStarIsoOfEq e₂ _
    obtain ⟨eadd⟩ := nonempty_iso_artinSchreierSheafOf_add V' ψ f g₀
    obtain ⟨etriv⟩ := nonempty_iso_upperStar_artinSchreierSheaf_of_isAlgClosed ψ
      (AffineSpace.homOfVector (s ≫ c) fun _ : PUnit.{u + 1} ↦ b)
    let I₃ : artinSchreierSheafOf V' ψ g₀ ≅ 𝟙_ _ :=
      upperStarIsoOfEq e₃ _ ≪≫
        (Etale.upperStarComp (ModuleCat.{u + 1} T) σ
          (AffineSpace.homOfVector (s ≫ c) fun _ : PUnit.{u + 1} ↦ b)).app _ ≪≫
        (σ)^*[ModuleCat.{u + 1} T].mapIso etriv ≪≫
        (Functor.Monoidal.εIso (σ)^*[ModuleCat.{u + 1} T]).symm
    exact ⟨I₁ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso _ I₃.symm ≪≫ eadd ≪≫ I₂.symm⟩

/-- The stalk of `F` vanishes at the geometric points where `z = 0`. -/
lemma isZero_sheafFiber_forgetSheaf_infinityKernelSheaf (ψ : AddChar k T) {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] (y : Spec (.of Ω) ⟶ 𝔸(PUnit.{u + 1}; Y₀))
    (hy : y.appTop (relPull z) = 0) :
    IsZero ((Scheme.pointSmallEtale y).sheafFiber.obj
      (forgetSheaf (infinityKernelSheaf c z ψ))) := by
  have hF : IsField Γ(Spec (.of Ω), ⊤) := Scheme.isField_Γ_Spec (Field.toIsField Ω)
  have hy' : y.base (IsLocalRing.closedPoint Ω) ∉ Set.range (infinityKernelOpen z).ι.base := by
    rw [Scheme.Opens.range_ι]
    intro hmem
    exact ((Scheme.Hom.appTop_ne_zero_iff_mem_basicOpen hF y _ _).2 hmem) hy
  have h₀ := Etale.isZero_uliftSheafFiber_openImmersionLowerShriek_obj AddCommGrpCat.{u + 1}
    (infinityKernelOpen z).ι y hy' (forgetSheaf (infinityKernelLisse c z ψ))
  have h₁ := h₀.of_iso
    (((Scheme.pointSmallEtale y).uliftSheafFiberIso AddCommGrpCat.{u + 1}).app _).symm
  exact h₁.of_iso ((Scheme.pointSmallEtale y).sheafFiber.mapIso
    ((openImmersionLowerShriekSheafForget₂Iso T (infinityKernelOpen z).ι).app _))

/-- **Local acyclicity of the Artin–Schreier kernel near infinity.** Assuming the transport
properties of local acyclicity, the projection `𝔸¹_{Y₀} ⟶ Y₀` is locally acyclic relative to
`F = j_! ℒ_ψ(x / z)` at every geometric point, for a character `ψ` with `ψ(a) - 1` a unit. -/
theorem isLocallyAcyclicRelative_infinityKernelSheaf
    (hR : LocallyAcyclicRetractStatement.{u}) (hS : LocallyAcyclicSourceOpenImmersionStatement.{u})
    (hF : LocallyAcyclicFiniteDirectImageStatement.{u})
    (hU : LocallyAcyclicUniversalHomeomorphismStatement.{u})
    (hC : LocallyAcyclicVanishingCyclesComparisonStatement.{u}) [Finite T]
    (ψ : AddChar k T) {a : k} (ha : IsUnit (ψ a - 1)) :
    IsLocallyAcyclicRelative (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀)
      (forgetSheaf (infinityKernelSheaf c z ψ)) := by
  intro Ω _ _ x
  have hΓ : IsField Γ(Spec (.of Ω), ⊤) := Scheme.isField_Γ_Spec (Field.toIsField Ω)
  by_cases hx : x.appTop (relCoord Y₀) = 0
  · by_cases hz : x.appTop (relPull z) = 0
    · let τ := infinityKernelTranslation c (1 : k)
      have hxτ : IsUnit ((x ≫ τ).appTop (relCoord Y₀)) := by
        rw [comp_infinityKernelTranslation_appTop, hx, zero_add, map_one]
        exact isUnit_one
      have hτz : (x ≫ τ).appTop (relPull z) = 0 := by
        rw [appTop_relPull, Category.assoc, infinityKernelTranslation_over, ← appTop_relPull, hz]
      -- local acyclicity of the translate
      have h₁ : IsLocallyAcyclicAtRelative (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀) x
          ((τ)^*[AddCommGrpCat.{u + 1}].obj (forgetSheaf (infinityKernelSheaf c z ψ))) := by
        have h := (hS τ (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀) x _).2 (by
          rw [← basicOpenLift_ι (x ≫ τ) (relCoord Y₀) hxτ]
          exact isLocallyAcyclicAtRelative_infinityKernelSheaf_of_source c z hR hS hF hU ψ ha _)
        rwa [infinityKernelTranslation_over] at h
      refine (hC _ x _ _ (isZero_sheafFiber_forgetSheaf_infinityKernelSheaf c z ψ x hz) ?_
        (fun Ω' _ _ t ↦ ?_)).2 h₁
      · exact (isZero_sheafFiber_forgetSheaf_infinityKernelSheaf c z ψ (x ≫ τ) hτz).of_iso
          ((Etale.upperStarCompSheafFiberIso AddCommGrpCat.{u + 1} τ x).app _)
      · let h := pullback.fst (localAcyclicityStrictMap (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀) x) t ≫
          Scheme.strictHenselizationStructuralMap x
        have hσ : h ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ = pullback.snd _ _ ≫
            (t ≫ Scheme.strictHenselizationStructuralMap (x ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀)) := by
          have hspec : localAcyclicityStrictMap (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀) x ≫
              Scheme.strictHenselizationStructuralMap (x ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀) =
              Scheme.strictHenselizationStructuralMap x ≫ 𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀ :=
            (Classical.choose_spec
              (existsUnique_localAcyclicityStrictMap (𝔸(PUnit.{u + 1}; Y₀) ↘ Y₀) x)).1.1
          simp only [h, Category.assoc]
          rw [← hspec, ← Category.assoc, pullback.condition, Category.assoc]
        obtain ⟨e⟩ := nonempty_iso_upperStar_infinityKernelSheaf_translation c z ψ 1 h
          (pullback.snd _ _) _ hσ
        exact ⟨upperStarForgetSheafIso h _ ≪≫
          (sheafCompose _ (forget₂ (ModuleCat.{u + 1} T) AddCommGrpCat.{u + 1})).mapIso e ≪≫
          (upperStarForgetSheafIso (h ≫ τ) _).symm ≪≫
          (Etale.upperStarComp AddCommGrpCat.{u + 1} h τ).app _⟩
    · have hu : IsUnit (x.appTop (relPull z)) := by
        let := hΓ.toField
        exact Ne.isUnit hz
      rw [← basicOpenLift_ι x (relPull z) hu]
      exact isLocallyAcyclicAtRelative_infinityKernelSheaf_of_open c z hR hS ψ _
  · have hu : IsUnit (x.appTop (relCoord Y₀)) := by
      let := hΓ.toField
      exact Ne.isUnit hx
    rw [← basicOpenLift_ι x (relCoord Y₀) hu]
    exact isLocallyAcyclicAtRelative_infinityKernelSheaf_of_source c z hR hS hF hU ψ ha _

end Translation

end Langlands.AlgebraicGeometry
