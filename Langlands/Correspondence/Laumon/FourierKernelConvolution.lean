import Langlands.Correspondence.Laumon.ArithmeticFourierTwistedCompact
import Langlands.Correspondence.Laumon.AffineLineCompactCohomology
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierPullback
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierLisse
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeConstructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleStratum
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CompactlySupported
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleClosedPushforward
import WeilConjectures.SmoothPurity.TateTwistPullback
import WeilConjectures.WeilSheaf.FourierInversion.Defs
import WeilConjectures.WeilSheaf.FourierInversion.AffinePlaneAdd
import WeilConjectures.AlgebraicGeometry.AffineSpace.ZeroLocus

/-!
# The arithmetic composite Fourier kernel from the cohomology of the affine line

This module proves `ArithmeticFourierKernelCohomologyReductionStatement` of the module
`AffineLineCompactCohomology`: the vanishing `RΓ_c(A_k̄, Lψ(x)) = 0` for `ψ ≠ 1` and the
computation `RΓ_c(A_k̄, Λ) ≅ Λ(-1)[-2]` imply `ArithmeticFourierKernelCohomologyStatement`
(Laumon 1987, proof of Proposition (1.2.2.2), pp. 142–143).

* `bcArtinSchreier ℓ Y hψ g` is the Artin–Schreier sheaf `Lψ(g)` of a function `g`, in degree
  `0`, as a bounded constructible complex; its pullbacks, tensor products and the case `g = 0` are
  `nonempty_bcUpperStar_bcArtinSchreier`, `nonempty_bcArtinSchreier_tensor` and
  `nonempty_bcArtinSchreier_zero`.
* `nonempty_bcLowerShriek_delta` is the delta kernel: for the trivial line bundle `π : Y ⟶ X`
  with fibre coordinate `s` and a function `h` on `X` with zero locus `i : Z ⟶ X`,
  `Rπ_! Lψ(h s) ≅ i_* Λ(-1)[-2]`.
* `arithmeticFourierKernelCohomology_of` applies it to `p₁₃ : A × A' × A'' ⟶ A × A''`, the
  function `x + x''` and the antidiagonal.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Geometry

/-- A cartesian square of underlying schemes of morphisms over `S` is cartesian over `S`. -/
private theorem isPullback_over {S : Scheme.{u}} {P X Y Z : Over S} {fst : P ⟶ X} {snd : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback fst.left snd.left f.left g.left) :
    IsPullback fst snd f g :=
  IsPullback.of_map (Over.forget S) (Over.OverMorphism.ext h.w) h

/-- Scaling the fibre coordinate of a trivial line bundle by a unit gives again a fibre
coordinate: if `(π, t) : Y ≅ U ×_S 𝔸¹_S`, then also `(π, a t) : Y ≅ U ×_S 𝔸¹_S` for a unit `a`
on `U`. -/
private theorem isPullback_mul_unit {S U Y : Scheme.{u}} {π : Y ⟶ U} {t : Y ⟶ 𝔸(PUnit.{u + 1}; S)}
    {p : U ⟶ S} (hπ : IsPullback π t p (𝔸(PUnit.{u + 1}; S) ↘ S)) (a : Γ(U, ⊤))
    (ha : IsUnit a) :
    IsPullback π (AffineSpace.homOfVector (π ≫ p) fun _ ↦
        π.appTop a * t.appTop (AffineSpace.coord S PUnit.unit)) p
      (𝔸(PUnit.{u + 1}; S) ↘ S) := by
  obtain ⟨b, hab⟩ := ha.exists_right_inv
  set x := AffineSpace.coord S PUnit.unit
  let q : Γ(U, ⊤) → (Y ⟶ 𝔸(PUnit.{u + 1}; S)) := fun c ↦
    AffineSpace.homOfVector (π ≫ p) fun _ ↦ π.appTop c * t.appTop x
  have hq : ∀ c, π ≫ p = q c ≫ (𝔸(PUnit.{u + 1}; S) ↘ S) := fun c ↦
    (AffineSpace.homOfVector_over _ _).symm
  let σ : Γ(U, ⊤) → (Y ⟶ Y) := fun c ↦ hπ.lift π (q c) (hq c)
  have hσπ : ∀ c, σ c ≫ π = π := fun c ↦ hπ.lift_fst _ _ _
  have hσt : ∀ c, σ c ≫ t = q c := fun c ↦ hπ.lift_snd _ _ _
  have hσx : ∀ c, (σ c).appTop (t.appTop x) = π.appTop c * t.appTop x := by
    intro c
    have := congrArg (fun φ : Y ⟶ 𝔸(PUnit.{u + 1}; S) ↦ φ.appTop x) (hσt c)
    simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
    rw [this]
    exact AffineSpace.homOfVector_appTop_coord _ _ _
  have hσΓ : ∀ c d, (σ c).appTop (π.appTop d) = π.appTop d := by
    intro c d
    have := congrArg (fun φ : Y ⟶ U ↦ φ.appTop d) (hσπ c)
    simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using this
  have hinv : ∀ c d, d * c = 1 → σ c ≫ σ d = 𝟙 Y := by
    intro c d hdc
    refine hπ.hom_ext ?_ ?_
    · rw [Category.assoc, hσπ, hσπ, Category.id_comp]
    · refine AffineSpace.hom_ext ?_ fun _ ↦ ?_
      · simp only [Category.assoc, ← hπ.w]
        rw [reassoc_of% (hσπ d), reassoc_of% (hσπ c), Category.id_comp]
      · simp only [Category.assoc, Category.id_comp, Scheme.Hom.comp_appTop,
          CommRingCat.comp_apply]
        rw [hσx d, map_mul, hσΓ c, hσx c, ← mul_assoc, ← map_mul, hdc, map_one, one_mul]
  have hba : b * a = 1 := by rw [mul_comm]; exact hab
  let e : Y ≅ Y := ⟨σ b, σ a, hinv b a hab, hinv a b hba⟩
  refine hπ.of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [e, hσπ]
  · simp only [Iso.refl_hom, Category.comp_id, e]
    change t = σ b ≫ q a
    rw [← hσt a, ← Category.assoc, hinv b a hab, Category.id_comp]
  · simp
  · simp

end Geometry

section ArtinSchreier

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The global sections of `Λ = ℚ̲̄_ℓ` form a nontrivial ring. -/
private theorem nontrivial_globalSections :
    Nontrivial (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) :=
  ⟨⟨1, 0, fun h ↦ Profinite.PadicAlgCl.one_ne_zero_end_regular ℓ
    (by rw [← map_one Mod.regularEndRingHom, h, map_zero])⟩⟩

variable {k}

/-- The Artin–Schreier sheaf of a global function is locally free over `Λ` for nontrivial `ψ`. -/
private theorem isLocallyFree_artinSchreier (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) (g : Γ(Y, ⊤)) :
    IsLocallyFree (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y)
      (condensedArtinSchreierSheafOf (Profinite.padicAlgClRingObj ℓ) k Y
        (condensedFourierCharacter k ℓ ψ) g) := by
  obtain ⟨_, ⟨U, hU⟩, _⟩ := condensedArtinSchreierSheafOf_lisse_tensor_inv k ℓ Y
    (condensedFourierCharacter k ℓ ψ) (condensedFourierCharacter_ne_one k ℓ ψ hψ) g g
  apply (isLocallyFree_iff _).2
  refine ⟨U, fun i ↦ ⟨1, ?_⟩⟩
  exact ⟨(hU i).some ≪≫
    (biproductUniqueIso (fun _ : Fin 1 ↦
      Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (U.X i)))).symm⟩

/-- The Artin–Schreier sheaf `Lψ(g)` of a global function `g` on a separated `k`-scheme `Y` of
finite type, placed in degree `0`, as a bounded constructible complex. -/
def bcArtinSchreier (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) (g : Γ(Y.left, ⊤)) :
    Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  letI : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  ⟨(DerivedCategory.singleFunctor _ 0).obj
      (condensedArtinSchreierSheafOf (Profinite.padicAlgClRingObj ℓ) k Y.left
        (condensedFourierCharacter k ℓ ψ) g),
    boundedConstructible_singleFunctor_zero_obj _ _
      (isLocallyFree_artinSchreier ℓ Y.left hψ g).isConstructibleModuleObject⟩

section Lemmas

variable {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)

/-- The pullback of `Lψ(f)` along `g` is `Lψ(g^* f)`. -/
theorem nonempty_bcUpperStar_bcArtinSchreier {X Y : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    (g : Y ⟶ X) (f : Γ(X.left, ⊤)) :
    Nonempty ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj
        (bcArtinSchreier ℓ X hψ f) ≅ bcArtinSchreier ℓ Y hψ (g.left.appTop f)) := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  let : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  have : g.left.IsOver (Spec (.of k)) := ⟨Over.w g⟩
  obtain ⟨e⟩ := nonempty_iso_condensedArtinSchreierSheafOf_derivedPullback
    (Profinite.padicAlgClRingObj ℓ) k g.left (condensedFourierCharacter k ℓ ψ) f
  exact ⟨(boundedConstructible _).fullyFaithfulι.preimageIso e⟩

/-- `Lψ(f) ⊗ Lψ(g) ≅ Lψ(f + g)`. -/
theorem nonempty_bcArtinSchreier_tensor (Y : Over (Spec (.of k)))
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] (f g : Γ(Y.left, ⊤)) :
    Nonempty (bcArtinSchreier ℓ Y hψ f ⊗ bcArtinSchreier ℓ Y hψ g ≅
      bcArtinSchreier ℓ Y hψ (f + g)) := by
  let : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  obtain ⟨_, _, ⟨et⟩, _⟩ := condensedArtinSchreierSheafOf_lisse_tensor_inv k ℓ Y.left
    (condensedFourierCharacter k ℓ ψ) (condensedFourierCharacter_ne_one k ℓ ψ hψ) f g
  exact ⟨(boundedConstructible _).fullyFaithfulι.preimageIso
    ((isLocallyFree_artinSchreier ℓ Y.left hψ f).singleFunctorTensorObjIso _ 0 ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso et)⟩

/-- `Lψ(0)` is the unit `Λ = Λ(0)[0]`. -/
theorem nonempty_bcArtinSchreier_zero (Y : Over (Spec (.of k)))
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] :
    Nonempty (bcArtinSchreier ℓ Y hψ 0 ≅ boundedConstructibleTateTwist ℓ Y 0 0) := by
  let : Y.left.Over (Spec (.of k)) := ⟨Y.hom⟩
  obtain ⟨_, _, h₃, h₄, _⟩ := condensedArtinSchreierSheafOf_lisse_tensor_inv k ℓ Y.left
    (condensedFourierCharacter k ℓ ψ) (condensedFourierCharacter_ne_one k ℓ ψ hψ) 0 0
  rw [add_zero] at h₃
  rw [neg_zero] at h₄
  obtain ⟨e₃⟩ := h₃
  obtain ⟨e₄⟩ := h₄
  let eR : Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y.left) ≅ 𝟙_ _ :=
    Iso.refl _
  exact ⟨(boundedConstructible _).fullyFaithfulι.preimageIso
    ((DerivedCategory.singleFunctor _ 0).mapIso (e₃.symm ≪≫ e₄ ≪≫ eR) ≪≫
      DerivedCategory.singleFunctorObjUnitIso _ ≪≫ (tateTwistDerivedZeroIso ℓ Y.left).symm ≪≫
      ((shiftFunctorZero _ ℤ).app _).symm)⟩

end Lemmas

end ArtinSchreier

section LineCohomology

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- The vanishing statement for the lower shriek of the structure map of the line, computed
with the compactification chosen by Nagata's theorem. -/
theorem isZero_bcLowerShriek_artinSchreier_line
    (hV : ArtinSchreierLineCompactCohomologyVanishingStatement.{u})
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) :
    IsZero ((boundedConstructibleLowerShriek ℓ (fourierLineStructure k)).obj
      (bcArtinSchreier ℓ (fourierLine k) hψ (lineCoordinate k))) := by
  let c : Compactification (fourierLineStructure k).left :=
    affineTraceLineCompactification (Spec (.of k))
  let e := (boundedConstructibleLowerShriekOfCompactificationIso_padicAlgCl ℓ
    (compactificationOverField (fourierLineStructure k)) c).app
      (bcArtinSchreier ℓ (fourierLine k) hψ (lineCoordinate k))
  refine IsZero.of_iso ?_ e
  refine IsZero.of_full_of_faithful_of_isZero (boundedConstructible _).ι _ ?_
  exact (hV k ℓ ψ hψ).of_iso
    ((boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ
      (f := fourierLineStructure k) c).app _)

/-- The affine line statement for the lower shriek of the structure map of the line, computed
with the compactification chosen by Nagata's theorem. -/
theorem nonempty_bcLowerShriek_unit_line (hT : AffineLineCompactCohomologyStatement.{u}) :
    Nonempty ((boundedConstructibleLowerShriek ℓ (fourierLineStructure k)).obj
        (boundedConstructibleTateTwist ℓ (fourierLine k) 0 0) ≅
      boundedConstructibleTateTwist ℓ (fourierBase k) (-1) (-2)) := by
  let c : Compactification (fourierLineStructure k).left :=
    affineTraceLineCompactification (Spec (.of k))
  obtain ⟨eT⟩ := hT k ℓ
  let e := (boundedConstructibleLowerShriekOfCompactificationIso_padicAlgCl ℓ
    (compactificationOverField (fourierLineStructure k)) c).app
      (boundedConstructibleTateTwist ℓ (fourierLine k) 0 0)
  have e₀ : (shiftFunctor _ (0 : ℤ)).obj (tateTwistDerived (affineLine k) ℓ 0) ≅
      𝟙_ (DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (affineLine k)) Ab.{u + 1})
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (affineLine k)))) :=
    (shiftFunctorZero _ ℤ).app _ ≪≫ tateTwistDerivedZeroIso ℓ _
  have e₁ := (rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ) c).mapIso
    e₀ ≪≫ eT
  have e₂ := (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ
      (f := fourierLineStructure k) c).app
    (boundedConstructibleTateTwist ℓ (fourierLine k) 0 0)
  exact ⟨e ≪≫ (boundedConstructible _).fullyFaithfulι.preimageIso (e₂ ≪≫ e₁)⟩

end LineCohomology

section BaseChange

variable {S : Scheme.{u}}

/-- The fibre product `Y ×_X X'` of underlying schemes, as an object over `S` through `X'`. -/
def overPullback {X Y X' : Over S} (π : Y ⟶ X) (g : X' ⟶ X) : Over S :=
  Over.mk (pullback.snd π.left g.left ≫ X'.hom)

/-- The first projection `Y ×_X X' ⟶ Y` over `S`. -/
def overPullbackFst {X Y X' : Over S} (π : Y ⟶ X) (g : X' ⟶ X) : overPullback π g ⟶ Y :=
  Over.homMk (pullback.fst π.left g.left) (by
    change pullback.fst π.left g.left ≫ Y.hom = pullback.snd π.left g.left ≫ X'.hom
    rw [← Over.w π, pullback.condition_assoc, Over.w g])

/-- The second projection `Y ×_X X' ⟶ X'` over `S`. -/
def overPullbackSnd {X Y X' : Over S} (π : Y ⟶ X) (g : X' ⟶ X) : overPullback π g ⟶ X' :=
  Over.homMk (pullback.snd π.left g.left) rfl

/-- The fibre product over `S` is cartesian. -/
theorem isPullback_overPullback {X Y X' : Over S} (π : Y ⟶ X) (g : X' ⟶ X) :
    IsPullback (overPullbackFst π g) (overPullbackSnd π g) π g :=
  isPullback_over (IsPullback.of_hasPullback π.left g.left)

instance {X Y X' : Over S} (π : Y ⟶ X) (g : X' ⟶ X) [LocallyOfFiniteType π.left]
    [LocallyOfFiniteType X'.hom] : LocallyOfFiniteType (overPullback π g).hom := by
  have : LocallyOfFiniteType (pullback.snd π.left g.left) := inferInstance
  exact inferInstanceAs (LocallyOfFiniteType (pullback.snd π.left g.left ≫ X'.hom))

instance {X Y X' : Over S} (π : Y ⟶ X) (g : X' ⟶ X) [QuasiCompact π.left]
    [QuasiCompact X'.hom] : QuasiCompact (overPullback π g).hom := by
  have : QuasiCompact (pullback.snd π.left g.left) := inferInstance
  exact inferInstanceAs (QuasiCompact (pullback.snd π.left g.left ≫ X'.hom))

instance {X Y X' : Over S} (π : Y ⟶ X) (g : X' ⟶ X) [IsSeparated π.left]
    [IsSeparated X'.hom] : IsSeparated (overPullback π g).hom := by
  have : IsSeparated (pullback.snd π.left g.left) := inferInstance
  exact inferInstanceAs (IsSeparated (pullback.snd π.left g.left ≫ X'.hom))

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

/-- Compact-support base change, as an isomorphism of objects. -/
theorem nonempty_bcUpperStar_bcLowerShriek {X Y X' Y' : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
    [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    Nonempty ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g).obj
        ((boundedConstructibleLowerShriek ℓ f).obj K) ≅
      (boundedConstructibleLowerShriek ℓ f').obj
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g').obj K)) :=
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  ⟨(asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).app K⟩

/-- Bounded constructible objects that are equal up to an equation of functions. -/
theorem nonempty_bcArtinSchreier_congr (Y : Over (Spec (.of k)))
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) {f g : Γ(Y.left, ⊤)} (h : f = g) :
    Nonempty (bcArtinSchreier ℓ Y hψ f ≅ bcArtinSchreier ℓ Y hψ g) := by
  subst h
  exact ⟨Iso.refl _⟩

end BaseChange

section Delta

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The function `h^* x · s^* x` on `Y`, for `π : Y ⟶ X`, `h : X ⟶ 𝔸¹` and `s : Y ⟶ 𝔸¹`. -/
abbrev deltaFunction (π : Y ⟶ X) (s : Y.left ⟶ affineLine k) (h : X.left ⟶ affineLine k) :
    Γ(Y.left, ⊤) :=
  π.left.appTop (h.appTop (lineCoordinate k)) * s.appTop (lineCoordinate k)

/-- The open set `h ≠ 0` of `X`, as an object over `k`. -/
def deltaOpen (h : X.left ⟶ affineLine k) : Over (Spec (.of k)) :=
  Over.mk ((X.left.basicOpen (h.appTop (lineCoordinate k))).ι ≫ X.hom)

/-- The inclusion of the open set `h ≠ 0`. -/
def deltaOpenι (h : X.left ⟶ affineLine k) : deltaOpen h ⟶ X :=
  Over.homMk (X.left.basicOpen (h.appTop (lineCoordinate k))).ι rfl

instance (h : X.left ⟶ affineLine k) : IsOpenImmersion (deltaOpenι h).left :=
  inferInstanceAs (IsOpenImmersion (X.left.basicOpen (h.appTop (lineCoordinate k))).ι)

instance (h : X.left ⟶ affineLine k) : QuasiCompact (deltaOpenι h).left := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  let U := X.left.basicOpen (h.appTop (lineCoordinate k))
  change QuasiCompact U.ι
  have : TopologicalSpace.NoetherianSpace U := U.ι.isOpenEmbedding.isInducing.noetherianSpace
  exact ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩

instance (h : X.left ⟶ affineLine k) : LocallyOfFiniteType (deltaOpen h).hom :=
  inferInstanceAs (LocallyOfFiniteType ((deltaOpenι h).left ≫ X.hom))

instance (h : X.left ⟶ affineLine k) : QuasiCompact (deltaOpen h).hom :=
  inferInstanceAs (QuasiCompact ((deltaOpenι h).left ≫ X.hom))

instance (h : X.left ⟶ affineLine k) : IsSeparated (deltaOpen h).hom :=
  inferInstanceAs (IsSeparated ((deltaOpenι h).left ≫ X.hom))

variable {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)
  (π : Y ⟶ X) [LocallyOfFiniteType π.left] [QuasiCompact π.left] [IsSeparated π.left]
  (s : Y.left ⟶ affineLine k)
  (hπ : IsPullback π.left s X.hom (affineLine k ↘ Spec (.of k)))
  (h : X.left ⟶ affineLine k)

include hπ in
/-- **Vanishing off the zero locus.** Over the open set `h ≠ 0`, the compact support
pushforward `Rπ_! Lψ(h s)` along the trivial line bundle `π` with fibre coordinate `s`
vanishes: after the base change along `h ≠ 0`, scaling the fibre coordinate by the unit `h`
identifies it with the pullback of `RΓ_c(𝔸¹, Lψ(x)) = 0`. -/
theorem isZero_bcUpperStar_deltaOpen
    (hV : ArtinSchreierLineCompactCohomologyVanishingStatement.{u}) :
    IsZero ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (deltaOpenι h)).obj
      ((boundedConstructibleLowerShriek ℓ π).obj
        (bcArtinSchreier ℓ Y hψ (deltaFunction π s h)))) := by
  let U := X.left.basicOpen (h.appTop (lineCoordinate k))
  let j := deltaOpenι h
  let πU := overPullbackSnd π j
  let j' := overPullbackFst π j
  let a : Γ(U, ⊤) := U.ι.appTop (h.appTop (lineCoordinate k))
  have ha : IsUnit a := X.left.isUnit_ι_appTop_basicOpen _
  let t : (overPullback π j).left ⟶ affineLine k := j'.left ≫ s
  have hπU : IsPullback πU.left t (deltaOpen h).hom (affineLine k ↘ Spec (.of k)) :=
    (IsPullback.of_hasPullback π.left j.left).flip.paste_vert hπ
  have hq := isPullback_mul_unit hπU a ha
  let qo : overPullback π j ⟶ fourierLine k :=
    Over.homMk (AffineSpace.homOfVector (πU.left ≫ (deltaOpen h).hom) fun _ ↦
      πU.left.appTop a * t.appTop (lineCoordinate k)) (AffineSpace.homOfVector_over _ _)
  let aU : deltaOpen h ⟶ fourierBase k := Over.homMk (deltaOpen h).hom (Category.comp_id _)
  have sq₂ : IsPullback qo πU (fourierLineStructure k) aU := isPullback_over hq.flip
  have hr : qo.left.appTop (lineCoordinate k) =
      πU.left.appTop a * t.appTop (lineCoordinate k) :=
    AffineSpace.homOfVector_appTop_coord _ _ _
  have heq : j'.left.appTop (deltaFunction π s h) = qo.left.appTop (lineCoordinate k) := by
    rw [hr]
    change (pullback.fst π.left U.ι).appTop
        (π.left.appTop (h.appTop (lineCoordinate k)) * s.appTop (lineCoordinate k)) =
      (pullback.snd π.left U.ι).appTop (U.ι.appTop (h.appTop (lineCoordinate k))) *
        (pullback.fst π.left U.ι ≫ s).appTop (lineCoordinate k)
    rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.condition,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]
  obtain ⟨e₁⟩ := nonempty_bcUpperStar_bcLowerShriek (isPullback_overPullback π j)
    (bcArtinSchreier ℓ Y hψ (deltaFunction π s h))
  obtain ⟨e₂⟩ := nonempty_bcUpperStar_bcArtinSchreier ℓ hψ j' (deltaFunction π s h)
  obtain ⟨e₃⟩ := nonempty_bcArtinSchreier_congr (overPullback π j) hψ heq
  obtain ⟨e₄⟩ := nonempty_bcUpperStar_bcArtinSchreier ℓ hψ qo (lineCoordinate k)
  obtain ⟨e₅⟩ := nonempty_bcUpperStar_bcLowerShriek sq₂
    (bcArtinSchreier ℓ (fourierLine k) hψ (lineCoordinate k))
  have h0 := isZero_bcLowerShriek_artinSchreier_line hV hψ
  have h1 := (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ aU).map_isZero h0
  exact h1.of_iso (e₁ ≪≫ (boundedConstructibleLowerShriek ℓ πU).mapIso (e₂ ≪≫ e₃ ≪≫ e₄.symm) ≪≫
    e₅.symm)

variable {Z : Over (Spec (.of k))} [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom] (i : Z ⟶ X)
  (hi : IsPullback Z.hom i.left (AffineSpace.zeroSection PUnit.{u + 1} (Spec (.of k))) h)

include hπ hi in
/-- **The zero locus.** Over the zero locus `i : Z ⟶ X` of `h`, the compact support
pushforward `Rπ_! Lψ(h s)` is `Λ(-1)[-2]`: after the base change along `i`, the kernel is
`Lψ(0) = Λ`, and the base change of `RΓ_c(𝔸¹, Λ) = Λ(-1)[-2]` along `Z ⟶ Spec k` applies. -/
theorem nonempty_bcUpperStar_deltaClosed
    (hT : AffineLineCompactCohomologyStatement.{u}) :
    Nonempty ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ i).obj
        ((boundedConstructibleLowerShriek ℓ π).obj
          (bcArtinSchreier ℓ Y hψ (deltaFunction π s h))) ≅
      boundedConstructibleTateTwist ℓ Z (-1) (-2)) := by
  let πZ := overPullbackSnd π i
  let i' := overPullbackFst π i
  have hif : i.left.appTop (h.appTop (lineCoordinate k)) = 0 := by
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← hi.w, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, AffineSpace.zeroSection_appTop_coord, map_zero]
  have hφ0 : i'.left.appTop (deltaFunction π s h) = 0 := by
    change (pullback.fst π.left i.left).appTop
      (π.left.appTop (h.appTop (lineCoordinate k)) * s.appTop (lineCoordinate k)) = 0
    rw [map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, pullback.condition,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hif, map_zero, zero_mul]
  let tZ : (overPullback π i).left ⟶ affineLine k := i'.left ≫ s
  have hπZ : IsPullback πZ.left tZ Z.hom (affineLine k ↘ Spec (.of k)) := by
    have := (IsPullback.of_hasPullback π.left i.left).flip.paste_vert hπ
    rwa [Over.w i] at this
  let tZo : overPullback π i ⟶ fourierLine k := Over.homMk tZ hπZ.w.symm
  let aZ : Z ⟶ fourierBase k := Over.homMk Z.hom (Category.comp_id _)
  have sq₂ : IsPullback tZo πZ (fourierLineStructure k) aZ := isPullback_over hπZ.flip
  obtain ⟨e₁⟩ := nonempty_bcUpperStar_bcLowerShriek (isPullback_overPullback π i)
    (bcArtinSchreier ℓ Y hψ (deltaFunction π s h))
  obtain ⟨e₂⟩ := nonempty_bcUpperStar_bcArtinSchreier ℓ hψ i' (deltaFunction π s h)
  obtain ⟨e₃⟩ := nonempty_bcArtinSchreier_congr (overPullback π i) hψ hφ0
  obtain ⟨e₄⟩ := nonempty_bcArtinSchreier_zero ℓ hψ (overPullback π i)
  let e₅ := boundedConstructibleUpperStarTateTwistIso ℓ tZo 0 0
  obtain ⟨e₆⟩ := nonempty_bcUpperStar_bcLowerShriek sq₂
    (boundedConstructibleTateTwist ℓ (fourierLine k) 0 0)
  obtain ⟨e₇⟩ := nonempty_bcLowerShriek_unit_line (k := k) (ℓ := ℓ) hT
  let e₈ := boundedConstructibleUpperStarTateTwistIso ℓ aZ (-1) (-2)
  exact ⟨e₁ ≪≫ (boundedConstructibleLowerShriek ℓ πZ).mapIso (e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ e₅.symm) ≪≫
    e₆.symm ≪≫ (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ aZ).mapIso e₇ ≪≫
    e₈⟩

include hπ hi in
/-- **The delta kernel** (the arithmetic form of the computation in the proof of Laumon,
Proposition (1.2.2.2)). For the trivial line bundle `π : Y ⟶ X` with fibre coordinate `s`, a
function `h` on `X` with zero locus `i : Z ⟶ X` and a nontrivial `ψ`,
`Rπ_! Lψ(h s) ≅ i_* Λ(-1)[-2]`, given (V) and (T). -/
theorem nonempty_bcLowerShriek_delta [IsClosedImmersion i.left]
    (hV : ArtinSchreierLineCompactCohomologyVanishingStatement.{u})
    (hT : AffineLineCompactCohomologyStatement.{u}) :
    Nonempty ((boundedConstructibleLowerShriek ℓ π).obj
        (bcArtinSchreier ℓ Y hψ (deltaFunction π s h)) ≅
      (boundedConstructibleLowerStarOfIsProper ℓ i).obj
        (boundedConstructibleTateTwist ℓ Z (-1) (-2))) := by
  let C := (boundedConstructibleLowerShriek ℓ π).obj (bcArtinSchreier ℓ Y hψ (deltaFunction π s h))
  let j := deltaOpenι h
  have hU := isZero_bcUpperStar_deltaOpen hψ π s hπ h hV
  have hU' : IsZero ((L((j.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).obj C.obj) :=
    (boundedConstructible _).ι.map_isZero hU
  have hrange : IsCompl (Set.range i.left.base) (Set.range j.left.base) := by
    have h₁ := range_eq_compl_basicOpen_of_isPullback h i.left Z.hom hi
    have h₂ : Set.range j.left.base =
        (X.left.basicOpen (h.appTop (lineCoordinate k)) : Set X.left) :=
      Scheme.Opens.range_ι _
    rw [h₂]
    rw [show Set.range i.left.base = _ from h₁]
    exact isCompl_compl.symm
  have := isIso_derivedUpperStarLowerStarAdjunction_unit_app_of_isZero
    (Profinite.padicAlgClRingObj ℓ) j.left i.left hrange hU'
  obtain ⟨eZ⟩ := nonempty_bcUpperStar_deltaClosed hψ π s hπ h i hi hT
  let u : C.obj ≅ (R((i.left)_*⟦Profinite.padicAlgClRingObj ℓ⟧)).obj
      ((L((i.left)^*⟦Profinite.padicAlgClRingObj ℓ⟧)).obj C.obj) :=
    asIso ((derivedUpperStarLowerStarAdjunction (Profinite.padicAlgClRingObj ℓ) i.left).unit.app
      C.obj)
  exact ⟨(boundedConstructible _).fullyFaithfulι.preimageIso (X := C)
      (Y := (boundedConstructibleLowerStarOfIsProper ℓ i).obj
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ i).obj C)) u ≪≫
    (boundedConstructibleLowerStarOfIsProper ℓ i).mapIso eZ⟩

end Delta

section Kernel

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1)

/-- The function `x x'` on `A × A'`. -/
abbrev planePairing (k : Type u) [Field k] : Γ((fourierPlane k).left, ⊤) :=
  (affinePlane.fst k).appTop (lineCoordinate k) * (affinePlane.snd k).appTop (lineCoordinate k)

/-- The arithmetic kernel is the Artin–Schreier sheaf of `x x'`. -/
theorem nonempty_arithmeticFourierKernel_iso :
    Nonempty (arithmeticFourierKernel k ℓ ψ ≅
      bcArtinSchreier ℓ (fourierPlane k) hψ (planePairing k)) := by
  have hstd : AffineSpace.stdPairing PUnit.{u + 1} (Spec (.of k)) = planePairing k := by
    rw [AffineSpace.stdPairing, Fintype.sum_unique]
    rfl
  obtain ⟨e⟩ := nonempty_bcArtinSchreier_congr (fourierPlane k) hψ hstd
  exact ⟨Iso.refl _ ≪≫ e⟩

omit [Fintype k] in
/-- The two kernels pulled back to `A × A' × A''` multiply to `Lψ((x + x'') x')`. -/
theorem planePairing_add :
    (fourierTripleProj₁₂ k).left.appTop (planePairing k) +
        (fourierTripleProj₂₃ k).left.appTop (planePairing k) =
      deltaFunction (fourierTripleProj₁₃ k) (affineTripleProduct.proj₁₂ k ≫ affinePlane.snd k)
        (affinePlane.add k) := by
  let X₁ := AffineSpace.coord (Spec (CommRingCat.of k)) PUnit.unit
  have h₁₂₃ : affineTripleProduct.proj₂₃ k ≫ affinePlane.fst k =
      affineTripleProduct.proj₁₂ k ≫ affinePlane.snd k :=
    pullback.condition.symm
  have e₁ : (affineTripleProduct.proj₁₃ k).appTop ((affinePlane.add k).appTop X₁) =
      (affineTripleProduct.proj₁₂ k ≫ affinePlane.fst k).appTop X₁ +
        (affineTripleProduct.proj₂₃ k ≫ affinePlane.snd k).appTop X₁ := by
    rw [affinePlane.add_appTop_coord, map_add]
    exact congrArg₂ (· + ·)
      (congrArg (fun f ↦ Scheme.Hom.appTop f X₁) (pullback.tripleProj₁₃_fst _ _ _))
      (congrArg (fun f ↦ Scheme.Hom.appTop f X₁) (pullback.tripleProj₁₃_snd _ _ _))
  have e₂ : (affineTripleProduct.proj₂₃ k).appTop (planePairing k) =
      (affineTripleProduct.proj₂₃ k ≫ affinePlane.fst k).appTop X₁ *
        (affineTripleProduct.proj₂₃ k ≫ affinePlane.snd k).appTop X₁ :=
    map_mul _ _ _
  have e₃ : (affineTripleProduct.proj₁₂ k).appTop (planePairing k) =
      (affineTripleProduct.proj₁₂ k ≫ affinePlane.fst k).appTop X₁ *
        (affineTripleProduct.proj₁₂ k ≫ affinePlane.snd k).appTop X₁ :=
    map_mul _ _ _
  change (affineTripleProduct.proj₁₂ k).appTop (planePairing k) +
      (affineTripleProduct.proj₂₃ k).appTop (planePairing k) =
    (affineTripleProduct.proj₁₃ k).appTop ((affinePlane.add k).appTop X₁) *
      (affineTripleProduct.proj₁₂ k ≫ affinePlane.snd k).appTop X₁
  rw [e₁, e₂, e₃, h₁₂₃]
  ring

end Kernel

/-- **The composite kernel from the two affine-line computations.** The arithmetic convolution
`Rp₁₃!(p₁₂^* Lψ(xx') ⊗ p₂₃^* Lψ(x'x''))` is the antidiagonal pushforward of `Λ(-1)[-2]`, given
the vanishing `RΓ_c(𝔸¹, Lψ(x)) = 0` for `ψ ≠ 1` and `RΓ_c(𝔸¹, Λ) ≅ Λ(-1)[-2]`. -/
theorem arithmeticFourierKernelCohomology_of
    (hV : ArtinSchreierLineCompactCohomologyVanishingStatement.{u})
    (hT : AffineLineCompactCohomologyStatement.{u}) :
    ArithmeticFourierKernelCohomologyStatement.{u} := by
  intro k _ _ ℓ _ _ ψ hψ
  have hi := affineLine.isPullback_antidiagonal (k₀ := k)
  have : IsClosedImmersion (fourierAntidiagonal k).left :=
    MorphismProperty.of_isPullback hi inferInstance
  obtain ⟨eK⟩ := nonempty_arithmeticFourierKernel_iso (ℓ := ℓ) hψ
  obtain ⟨e₁⟩ := nonempty_bcUpperStar_bcArtinSchreier ℓ hψ (fourierTripleProj₁₂ k) (planePairing k)
  obtain ⟨e₂⟩ := nonempty_bcUpperStar_bcArtinSchreier ℓ hψ (fourierTripleProj₂₃ k) (planePairing k)
  obtain ⟨e₃⟩ := nonempty_bcArtinSchreier_tensor ℓ hψ (fourierTriple k)
    ((fourierTripleProj₁₂ k).left.appTop (planePairing k))
    ((fourierTripleProj₂₃ k).left.appTop (planePairing k))
  obtain ⟨e₄⟩ := nonempty_bcArtinSchreier_congr (fourierTriple k) hψ (planePairing_add (k := k))
  obtain ⟨e₅⟩ := nonempty_bcLowerShriek_delta hψ (fourierTripleProj₁₃ k)
    (affineTripleProduct.proj₁₂ k ≫ affinePlane.snd k) affineTripleProduct.isPullback_proj₁₃
    (affinePlane.add k) (fourierAntidiagonal k) hi hV hT
  exact ⟨(boundedConstructibleLowerShriek ℓ (fourierTripleProj₁₃ k)).mapIso
      (tensorIso
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierTripleProj₁₂ k)).mapIso eK ≪≫ e₁)
        ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
          (fourierTripleProj₂₃ k)).mapIso eK ≪≫ e₂) ≪≫ e₃ ≪≫ e₄) ≪≫ e₅⟩

/-- **The reduction of the composite kernel to the two affine-line computations.** -/
theorem arithmeticFourierKernelCohomologyReduction :
    ArithmeticFourierKernelCohomologyReductionStatement.{u} :=
  fun hV hT ↦ arithmeticFourierKernelCohomology_of hV hT

end Langlands.Henniart.Laumon
