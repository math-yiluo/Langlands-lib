import Langlands.Correspondence.Laumon.LocalTameFourier
import Langlands.Correspondence.Laumon.FieldMonodromyLadic
import Langlands.Correspondence.Laumon.LocalFourierStalkEquivariance
import Langlands.LinearAlgebra.FiniteOrderOnExtension
import Mathlib.RingTheory.Finiteness.Finsupp

/-!
# Dévissage of tame local Fourier stalks

In a short exact sequence of tame inputs, use exactness on the transformed stalks to add
ranks, and finite order of wild inertia operators to propagate tameness.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "ΓΛ" => MonObj.Γ Λ
local notation "η" => puncturedEnd k FourierEnd.zero
local notation "Lisse" => ProEtale.LisseSheaf ℓ η
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

/-- The geometric generic rank, measured over `ℚ̄_ℓ`. -/
abbrev endLisseRank (V : Lisse) : ℕ :=
  Module.finrank (PadicAlgCl ℓ) (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V)

variable [Fintype k] [Fact (ringChar k ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ))
  (φ : LocalFourierPhase) (S : LocalFourierSystem k)

local notation "F" => fun V => localFourierStalk ℓ ψ φ (localFourierInput ℓ V)
local notation "act" => fun V => localFourierStalkAction ℓ ψ φ S (localFourierInput ℓ V)

/-- The stalk map of the local Fourier transform on degree-zero lisse inputs. -/
abbrev localFourierLisseMap {A B : Lisse} (f : A.obj ⟶ B.obj) : F A ⟶ F B :=
  localFourierStalkMap ℓ ψ φ S
    ((DerivedCategory.singleFunctor _ 0).map ((ProEtale.adicSheafEquivCondensedMod ℓ η).functor.map f))

/-- The desired output rank of a tame lisse sheaf of rank `n` in each phase. -/
def tameFourierRank (φ : LocalFourierPhase) (n : ℕ) : ℕ :=
  match φ with
  | .zeroInfinity | .infinityZero => n
  | .infinityInfinity => 0

/-- The stalk is finite with the prescribed rank, and wild inertia acts trivially. -/
def HasTameLocalFourierStalk (V : Lisse) : Prop :=
  Module.Finite ΓΛ (F V) ∧ Module.finrank ΓΛ (F V) = tameFourierRank φ (endLisseRank ℓ V) ∧
    ∀ σ ∈ endWildInertia k, act V σ = 𝟙 _

/-- Exactness on geometric stalks of all three local Fourier transforms of tame lisse sheaves.
The maps are the maps of vanishing cycles evaluated on the degree-zero inputs. -/
def TameLocalFourierStalkExactness : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)), ψ ≠ 1 → ∀ (φ : LocalFourierPhase) (S : LocalFourierSystem k)
    (A B C : ProEtale.LisseSheaf ℓ (puncturedEnd k .zero)),
    IsTameEndLisse k ℓ A → IsTameEndLisse k ℓ B → IsTameEndLisse k ℓ C →
    ∀ (f : A.obj ⟶ B.obj) (g : B.obj ⟶ C.obj) (hfg : f ≫ g = 0),
      (ShortComplex.mk f g hfg).ShortExact →
      Function.Injective (localFourierLisseMap ℓ ψ φ S f) ∧
      Function.Surjective (localFourierLisseMap ℓ ψ φ S g) ∧
      Function.Exact (localFourierLisseMap ℓ ψ φ S f) (localFourierLisseMap ℓ ψ φ S g)

private def coefficientEquiv : PadicAlgCl ℓ ≃+* MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ) := by
  letI : Nontrivial (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) := by
    refine ⟨0, 1, fun h ↦ Profinite.PadicAlgCl.one_ne_zero_end_regular ℓ ?_⟩
    have h' := congrArg (Mod.regularEndRingHom (R := Profinite.padicAlgClRingObj.{u} ℓ)) h
    simpa only [map_zero, map_one] using h'.symm
  exact RingEquiv.ofBijective (Profinite.PadicAlgCl.constRingHom ℓ)
    ⟨(Profinite.PadicAlgCl.constRingHom ℓ).injective, Profinite.PadicAlgCl.constRingHom_surjective ℓ⟩

private abbrev coefficientField : Field (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) :=
  ((coefficientEquiv.{u} ℓ).symm.isField (Field.toIsField _)).toField

private theorem coefficientCharZero : CharZero (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) :=
  charZero_of_injective_ringHom (f := (coefficientEquiv.{u} ℓ).toRingHom)
    (coefficientEquiv.{u} ℓ).injective

/-- A finite infinity-to-infinity stalk of the prescribed tame rank is zero. -/
theorem HasTameLocalFourierStalk.isZero {V : Lisse}
    (h : HasTameLocalFourierStalk ℓ ψ .infinityInfinity S V) :
    IsZero (localFourierInfinityInfinity ℓ ψ V) := by
  let := coefficientField.{u} ℓ
  have := h.1
  exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp h.2.1)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
set_option maxHeartbeats 600000 in
theorem endLisseRank_add_of_shortExact {A B C : Lisse}
    {f : A.obj ⟶ B.obj} {g : B.obj ⟶ C.obj} {hfg : f ≫ g = 0}
    (h : (ShortComplex.mk f g hfg).ShortExact) :
    endLisseRank ℓ B = endLisseRank ℓ A + endLisseRank ℓ C := by
  let stalk (V : Lisse) : ModuleCat (PadicAlgCl ℓ) :=
    ProEtale.LisseMonodromy.StalkSpace (fieldGeometricPoint (endField k) (endGenericClosure k)) V
  let f' := adicStalkMap ℓ (endField k) (endGenericClosure k) f
  let g' := adicStalkMap ℓ (endField k) (endGenericClosure k) g
  obtain ⟨hf, hg, hex⟩ : Function.Injective f' ∧ Function.Surjective g' ∧
      LinearMap.range f' = LinearMap.ker g' :=
    adicStalkMap_shortExact_field ℓ (endField k) (endGenericClosure k) (ShortComplex.mk f g hfg) h
  have hfinite : Module.Finite (PadicAlgCl ℓ) (stalk B) :=
    (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) B).property
  exact @LinearMap.finrank_eq_add_of_exact (PadicAlgCl ℓ) (stalk A) (stalk B) (stalk C)
    _ _ _ _ _ _ _ f' g' hfinite hf hg (LinearMap.exact_iff.mpr hex.symm)

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
private theorem isZero_of_endLisseRank_eq_zero (V : Lisse) (h : endLisseRank ℓ V = 0) :
    IsZero V.obj := by
  have hsub : Subsingleton (fieldMonodromyRepresentation ℓ (endField k) (endGenericClosure k) V) :=
    Module.finrank_zero_iff.mp h
  have := fieldMonodromyFunctor_faithful ℓ (endField k) (endGenericClosure k)
  let f : V ⟶ V := ObjectProperty.homMk (0 : V.obj ⟶ V.obj)
  have hf : 𝟙 V = f := by
    apply (fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).map_injective
    apply (FiniteRepresentation.homEquiv _ _).injective
    ext v
    exact @Subsingleton.elim _ hsub _ _
  exact (IsZero.iff_id_eq_zero _).mpr (congrArg (fun g : V ⟶ V => g.hom) hf)

/-- The stalk map of a morphism of lisse inputs intertwines wild inertia. -/
theorem localFourierLisseMap_wild_equivariant {A B : Lisse} (f : A.obj ⟶ B.obj)
    {σ : Gal(endGenericClosure k/endField k)} (hσ : σ ∈ endWildInertia k) :
    act A σ ≫ localFourierLisseMap ℓ ψ φ S f = localFourierLisseMap ℓ ψ φ S f ≫ act B σ :=
  localFourierStalkMap_wild_equivariant ℓ ψ φ S _ hσ

/-- An injective endomorphism whose kernel is its own range is defined on a subsingleton. -/
private theorem subsingleton_of_injective_of_exact {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {g : M →ₗ[R] M} (hinj : Function.Injective g) (hex : Function.Exact g g) :
    Subsingleton M := by
  refine ⟨fun x y => ?_⟩
  have h0 (z : M) : z = 0 := by
    have hgz : g (g z) = 0 := (hex (g z)).2 ⟨z, rfl⟩
    have hz : g z = 0 := hinj (hgz.trans g.map_zero.symm)
    exact hinj (hz.trans g.map_zero.symm)
  rw [h0 x, h0 y]

set_option maxHeartbeats 600000 in
/-- Exactness forces the local Fourier stalks of a rank-zero input to vanish. -/
theorem hasTameLocalFourierStalk_of_rank_zero
    (hExact : TameLocalFourierStalkExactness.{u}) (hψ : ψ ≠ 1) (V : Lisse)
    (hV : IsTameEndLisse k ℓ V) (hr : endLisseRank ℓ V = 0) :
    HasTameLocalFourierStalk ℓ ψ φ S V := by
  let := coefficientField.{u} ℓ
  have hZ := isZero_of_endLisseRank_eq_zero ℓ V hr
  let f := 𝟙 V.obj
  have hfg : f ≫ f = 0 := hZ.eq_of_src _ _
  have h : (ShortComplex.mk f f hfg).ShortExact :=
    { exact := ShortComplex.exact_of_isZero_X₂ _ hZ
      mono_f := inferInstanceAs (Mono (𝟙 V.obj))
      epi_g := inferInstanceAs (Epi (𝟙 V.obj)) }
  obtain ⟨hinj, -, hex⟩ := hExact k ℓ ψ hψ φ S V V V hV hV hV f f hfg h
  have : Subsingleton (F V) :=
    subsingleton_of_injective_of_exact (g := (localFourierLisseMap ℓ ψ φ S f).hom) hinj hex
  refine ⟨inferInstance, ?_, fun _ _ => ?_⟩
  · rw [Module.finrank_zero_of_subsingleton (R := ΓΛ) (M := F V), hr]
    cases φ <;> rfl
  · ext v
    exact Subsingleton.elim _ _

set_option maxHeartbeats 600000 in
/-- In a short exact sequence, short exactness of the transformed stalks adds the desired ranks.
If wild inertia acts by finite-order operators on the middle stalk, trivial wild action on the
ends implies trivial wild action on the middle. -/
theorem hasTameLocalFourierStalk_of_shortExact (hExact : TameLocalFourierStalkExactness.{u})
    (hψ : ψ ≠ 1) {A B C : Lisse} (hA : IsTameEndLisse k ℓ A) (hB : IsTameEndLisse k ℓ B)
    (hC : IsTameEndLisse k ℓ C) {f : A.obj ⟶ B.obj} {g : B.obj ⟶ C.obj} {hfg : f ≫ g = 0}
    (h : (ShortComplex.mk f g hfg).ShortExact)
    (horder : ∀ σ ∈ endWildInertia k, IsOfFinOrder (act B σ).hom)
    (hFA : HasTameLocalFourierStalk ℓ ψ φ S A) (hFC : HasTameLocalFourierStalk ℓ ψ φ S C) :
    HasTameLocalFourierStalk ℓ ψ φ S B := by
  let := coefficientField.{u} ℓ
  have := coefficientCharZero.{u} ℓ
  obtain ⟨hinj, hsurj, hex⟩ := hExact k ℓ ψ hψ φ S A B C hA hB hC f g hfg h
  have := hFA.1
  have := hFC.1
  have : Module.Finite ΓΛ (F B) := Module.Finite.of_exact
    (f := (localFourierLisseMap ℓ ψ φ S f).hom) (g := (localFourierLisseMap ℓ ψ φ S g).hom)
    hex hsurj
  refine ⟨inferInstance, ?_, fun σ hσ => ?_⟩
  · have hadd := LinearMap.finrank_eq_add_of_exact
      (f := (localFourierLisseMap ℓ ψ φ S f).hom) (g := (localFourierLisseMap ℓ ψ φ S g).hom)
      hinj hsurj hex
    rw [hadd, hFA.2.1, hFC.2.1, endLisseRank_add_of_shortExact ℓ h]
    cases φ <;> rfl
  · apply ModuleCat.hom_injective
    have hfσ := localFourierLisseMap_wild_equivariant ℓ ψ φ S f hσ
    have hgσ := localFourierLisseMap_wild_equivariant ℓ ψ φ S g hσ
    rw [hFA.2.2 σ hσ, Category.id_comp] at hfσ
    rw [hFC.2.2 σ hσ, Category.comp_id] at hgσ
    exact LinearMap.eq_one_of_isOfFinOrder_of_exact
      (f := (localFourierLisseMap ℓ ψ φ S f).hom) (g := (localFourierLisseMap ℓ ψ φ S g).hom)
      hex (horder σ hσ)
      (fun x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hfσ.symm) x)
      (fun y => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hgσ) y)

end Langlands.Henniart.Laumon
