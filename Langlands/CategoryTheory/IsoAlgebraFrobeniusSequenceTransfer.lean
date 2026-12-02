import Langlands.MathlibBase
import Langlands.CategoryTheory.IsoAlgebraFrobeniusSequence

/-! # Transfer of the Frobenius sequence along exact functors

Let `L ⊣ R` be an adjunction between abelian categories, `T` an autoequivalence of the target of
`L` and `e : L ⋙ T ≅ L`, and write `ψ_N = transportAut e adj (ofCompIso e N)` (`frobAut e adj N`)
for the Frobenius automorphism of `R (L N)`.

* `Langlands.IsoAlgebra.unitIsoLocus_ofCompIsoAdjunction_iff`: the unit of
  `ofCompIsoAdjunction e adj` is an isomorphism at `N` if and only if the unit
  `N ⟶ R (L N)` of `L ⊣ R` is a monomorphism and `N ⟶ R (L N) ⟶ R (L N)`, with second map
  `ψ_N - 𝟙`, is exact.
* `Langlands.IsoAlgebra.rightAcyclic_map_of_iso`: an exact functor `Ψ` with `Ψ ⋙ R ≅ R' ⋙ Φ` for
  an exact `Φ`, sending injective objects to `R`-acyclic objects, sends `R'`-acyclic objects to
  `R`-acyclic objects.
* `Langlands.IsoAlgebra.frobeniusSequence_map_of_iso`: the property
  `Langlands.IsoAlgebra.frobeniusSequence` passes from `N` to `Φ N` along an exact functor `Φ`,
  given an isomorphism `R (L (Φ N)) ≅ Φ (R' (L' N))` compatible with the units and the Frobenius
  automorphisms, and the transfer of acyclicity.
-/

noncomputable section

universe v u v' u'

open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor

namespace Langlands.IsoAlgebra

section Unit

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D]
  {L : C ⥤ D} {T : D ⥤ D} (e : L ⋙ T ≅ L) {R : D ⥤ C} (adj : L ⊣ R) [T.IsEquivalence]

/-- The Frobenius automorphism `ψ_N = transportAut e adj (ofCompIso e N)` as an endomorphism
of `R (L N)`. -/
def frobAut (N : C) : R.obj (L.obj N) ⟶ R.obj (L.obj N) :=
  transportAut e adj ((ofCompIso e).obj N)

lemma transportAutSubIdEpi_iff (N : C) :
    TransportAutSubIdEpi e adj ((ofCompIso e).obj N) ↔ Epi (frobAut e adj N - 𝟙 _) :=
  Iff.rfl

/-- The inclusion of the invariants of `ψ_N` into `R (L N)`. -/
def invι (N : C) : (ofCompIso e ⋙ ofCompIsoRightAdjoint e adj).obj N ⟶ R.obj (L.obj N) :=
  invariantsι ((IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))).obj
    ((ofCompIso e).obj N))

lemma invι_frobAut_sub_id (N : C) : invι e adj N ≫ (frobAut e adj N - 𝟙 _) = 0 :=
  invariantsι_aut_sub_id _

instance (N : C) : Mono (invι e adj N) :=
  inferInstanceAs (Mono (invariantsι _))

/-- The inclusion of the invariants is a kernel of `ψ_N - 𝟙`. -/
def isLimitInvι (N : C) :
    IsLimit (KernelFork.ofι (invι e adj N) (invι_frobAut_sub_id e adj N)) := by
  let K := (IsoAlgebra.mapOfNatIso (IsoAlgebra.mateIso adj (exchangeIso e))).obj
    ((ofCompIso e).obj N)
  have h := Preadditive.isLimitKernelForkOfFork (equalizerIsEqualizer (aut K) (𝟙 K.carrier))
  exact h

/-- The unit of `ofCompIsoAdjunction e adj` followed by the inclusion of the invariants is the
unit of `L ⊣ R`. -/
lemma ofCompIsoAdjunction_unit_app_invι (N : C) :
    (ofCompIsoAdjunction e adj).unit.app N ≫ invι e adj N = adj.unit.app N := by
  simp only [ofCompIsoAdjunction, Adjunction.ofNatIsoLeft, Adjunction.comp_unit_app,
    NatTrans.comp_app, Functor.whiskerRight_app, invι, invariantsι, Functor.comp_map]
  erw [Category.assoc, Category.assoc, invariants_map_ι]
  have key : ∀ {K K' : IsoAlgebra (𝟭 C)} (φ : K ⟶ K') {Z : C} (h : K'.carrier ⟶ Z),
      (invariants C).map φ ≫ equalizer.ι (aut K') (𝟙 K'.carrier) ≫ h =
        equalizer.ι (aut K) (𝟙 K.carrier) ≫ φ.hom.f ≫ h := by
    intro K K' φ Z h
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ h) (invariants_map_ι φ)).trans (Category.assoc _ _ _))
  refine (congrArg ((trivialInvariantsAdjunction C).unit.app N ≫ ·) (key _ _)).trans ?_
  simp only [trivialInvariantsAdjunction, Adjunction.mkOfHomEquiv_unit_app]
  erw [trivialHomEquiv_apply_ι_assoc]
  simp only [ofCompIsoIso, IsoAlgebra.id_hom_f, Iso.symm_hom, NatIso.ofComponents_inv_app,
    IsoAlgebra.mapOfNatIso_map_hom_f]
  exact (Category.id_comp _).trans
    ((congrArg (adj.unit.app N ≫ ·) (R.map_id _)).trans (Category.comp_id _))

lemma unit_app_comp_frobAut_sub_id (N : C) :
    adj.unit.app N ≫ (frobAut e adj N - 𝟙 _) = 0 := by
  rw [← ofCompIsoAdjunction_unit_app_invι e adj N, Category.assoc, invι_frobAut_sub_id,
    Limits.comp_zero]

/-- The Frobenius sequence `N ⟶ R (L N) ⟶ R (L N)`, with second map `ψ_N - 𝟙`. -/
@[simps]
def frobeniusShortComplex (N : C) : ShortComplex C :=
  ShortComplex.mk (adj.unit.app N) (frobAut e adj N - 𝟙 _) (unit_app_comp_frobAut_sub_id e adj N)

/-- The unit of `ofCompIsoAdjunction e adj` is an isomorphism at `N` if and only if the
Frobenius sequence `0 ⟶ N ⟶ R (L N) ⟶ R (L N)` is exact. -/
lemma unitIsoLocus_ofCompIsoAdjunction_iff (N : C) :
    Langlands.Adjunction.unitIsoLocus (ofCompIsoAdjunction e adj) N ↔
      (frobeniusShortComplex e adj N).Exact ∧ Mono (adj.unit.app N) := by
  let u := (ofCompIsoAdjunction e adj).unit.app N
  have hu : u ≫ invι e adj N = adj.unit.app N := ofCompIsoAdjunction_unit_app_invι e adj N
  have hι := isLimitInvι e adj N
  rw [Langlands.Adjunction.unitIsoLocus_iff]
  refine Iff.trans ?_ (frobeniusShortComplex e adj N).exact_and_mono_f_iff_f_is_kernel.symm
  constructor
  · intro h
    refine ⟨IsLimit.ofIsoLimit hι (Fork.ext (asIso u).symm ?_)⟩
    change inv u ≫ adj.unit.app N = invι e adj N
    rw [← hu, IsIso.inv_hom_id_assoc]
  · rintro ⟨hl⟩
    let i := hl.conePointUniqueUpToIso hι
    have : i.hom = u := (cancel_mono (invι e adj N)).1
      ((hl.conePointUniqueUpToIso_hom_comp hι WalkingParallelPair.zero).trans hu.symm)
    change IsIso u
    exact ⟨⟨i.inv, by rw [← this]; exact i.hom_inv_id, by rw [← this]; exact i.inv_hom_id⟩⟩

end Unit

section Acyclic

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasInjectiveResolutions D]
  {C' : Type*} [Category* C'] [Abelian C'] {D' : Type*} [Category* D'] [Abelian D']
  [HasInjectiveResolutions D']

/-- **Transfer of acyclicity.** Let `R : D ⥤ C` and `R' : D' ⥤ C'` be additive left exact
functors. Let `Ψ : D' ⥤ D` be additive and exact and `Φ : C' ⥤ C` additive and right exact, with
`Ψ ⋙ R ≅ R' ⋙ Φ`. If `Ψ` sends injective objects to `R`-acyclic objects, it sends `R'`-acyclic
objects to `R`-acyclic objects. -/
theorem rightAcyclic_map_of_iso (R : D ⥤ C) [R.Additive] [PreservesFiniteLimits R]
    (R' : D' ⥤ C') [R'.Additive] [PreservesFiniteLimits R']
    (Φ : C' ⥤ C) [Φ.Additive] [PreservesFiniteColimits Φ]
    (Ψ : D' ⥤ D) [Ψ.Additive] [PreservesFiniteLimits Ψ] [PreservesFiniteColimits Ψ]
    (β : Ψ ⋙ R ≅ R' ⋙ Φ) (hinj : ∀ (I : D') [Injective I], R.rightAcyclic (Ψ.obj I))
    {Y : D'} (hY : R'.rightAcyclic Y) : R.rightAcyclic (Ψ.obj Y) := by
  have := enoughInjectives_of_hasInjectiveResolutions (C := D')
  intro q
  induction q generalizing Y with
  | zero =>
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
    have hS : S.ShortExact := .mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
    have hΨS : (S.map Ψ).ShortExact := hS.map_of_exact Ψ
    obtain ⟨δ, w₁, w₂, h₁, h₂⟩ := hΨS.exists_rightDerived_δ_exact R 0
    have hR' : Epi (R'.map S.g) := (hS.map_of_rightAcyclic hY).epi_g
    have hR : Epi (R.map (Ψ.map S.g)) := by
      have hβ := β.hom.naturality S.g
      have : R.map (Ψ.map S.g) = β.hom.app S.X₂ ≫ Φ.map (R'.map S.g) ≫ β.inv.app S.X₃ := by
        simp only [Functor.comp_obj, Functor.comp_map] at hβ ⊢
        rw [← Category.assoc, ← hβ, Category.assoc, Iso.hom_inv_id_app]
        exact (Category.comp_id _).symm
      rw [this]
      infer_instance
    have : Epi ((R.rightDerived 0).map (S.map Ψ).g) := by
      rw [← NatIso.naturality_2 R.rightDerivedZeroIsoSelf (S.map Ψ).g]
      change Epi (_ ≫ R.map (Ψ.map S.g) ≫ _)
      infer_instance
    exact h₂.isZero_X₂_iff.2 ⟨h₁.epi_f_iff.1 this,
      ((hinj S.X₂) 0).eq_of_tgt _ _⟩
  | succ q ih =>
    let S := ShortComplex.mk (Injective.ι Y) (cokernel.π (Injective.ι Y)) (cokernel.condition _)
    have hS : S.ShortExact := .mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance
    have hΨS : (S.map Ψ).ShortExact := hS.map_of_exact Ψ
    have hQ : R'.rightAcyclic S.X₃ := hS.rightAcyclic_X₃ hY (Functor.rightAcyclic_of_injective _)
    obtain ⟨δ, w₁, w₂, -, h₂⟩ := hΨS.exists_rightDerived_δ_exact R (q + 1)
    exact h₂.isZero_X₂_iff.2 ⟨(ih hQ).eq_of_src _ _, ((hinj S.X₂) (q + 1)).eq_of_tgt _ _⟩

end Acyclic

section Transfer

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  {L : C ⥤ D} {T : D ⥤ D} (e : L ⋙ T ≅ L) {R : D ⥤ C} (adj : L ⊣ R) [T.IsEquivalence]
  [R.Additive] [HasInjectiveResolutions D]
  {C' : Type*} [Category* C'] [Abelian C'] {D' : Type*} [Category* D'] [Abelian D']
  {L' : C' ⥤ D'} {T' : D' ⥤ D'} (e' : L' ⋙ T' ≅ L') {R' : D' ⥤ C'} (adj' : L' ⊣ R')
  [T'.IsEquivalence] [R'.Additive] [HasInjectiveResolutions D']

/-- **Transfer of the Frobenius sequence.** Let `Φ : C' ⥤ C` be an exact functor and `N` an object
of `C'`. Let `θ : R (L (Φ N)) ≅ Φ (R' (L' N))` be an isomorphism carrying the unit of `L ⊣ R` at
`Φ N` to the image under `Φ` of the unit of `L' ⊣ R'` at `N`, and `ψ_{Φ N}` to the image of
`ψ_N`. If `L (Φ N)` is `R`-acyclic whenever `L' N` is `R'`-acyclic, then the Frobenius sequence
of `N` passes to `Φ N`. -/
theorem frobeniusSequence_map_of_iso (Φ : C' ⥤ C) [Φ.Additive] [PreservesFiniteLimits Φ]
    [PreservesFiniteColimits Φ] (N : C')
    (θ : R.obj (L.obj (Φ.obj N)) ≅ Φ.obj (R'.obj (L'.obj N)))
    (hunit : adj.unit.app (Φ.obj N) ≫ θ.hom = Φ.map (adj'.unit.app N))
    (haut : frobAut e adj (Φ.obj N) ≫ θ.hom = θ.hom ≫ Φ.map (frobAut e' adj' N))
    (hacyc : R'.rightAcyclic (L'.obj N) → R.rightAcyclic (L.obj (Φ.obj N)))
    (h : frobeniusSequence e' adj' N) : frobeniusSequence e adj (Φ.obj N) := by
  obtain ⟨h₁, h₂, h₃⟩ := (frobeniusSequence_iff e' adj' N).1 h
  have hsub' : (frobAut e adj (Φ.obj N) - 𝟙 _) ≫ θ.hom =
      θ.hom ≫ Φ.map (frobAut e' adj' N - 𝟙 _) := by
    rw [Φ.map_sub, Φ.map_id, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
      Category.comp_id, haut]
  have hsub : (frobAut e adj (Φ.obj N) - 𝟙 _) =
      θ.hom ≫ Φ.map (frobAut e' adj' N - 𝟙 _) ≫ θ.inv := by
    rw [← reassoc_of% hsub', θ.hom_inv_id, Category.comp_id]
  refine (frobeniusSequence_iff e adj (Φ.obj N)).2 ⟨?_, ?_, hacyc h₃⟩
  · obtain ⟨hex, hmono⟩ := (unitIsoLocus_ofCompIsoAdjunction_iff e' adj' N).1 h₁
    have hΦ : ((frobeniusShortComplex e' adj' N).map Φ).Exact := hex.map Φ
    refine (unitIsoLocus_ofCompIsoAdjunction_iff e adj (Φ.obj N)).2 ⟨?_, ?_⟩
    · have iso : frobeniusShortComplex e adj (Φ.obj N) ≅ (frobeniusShortComplex e' adj' N).map Φ :=
        ShortComplex.isoMk (Iso.refl _) θ θ ((Category.id_comp _).trans hunit.symm) hsub'.symm
      exact ShortComplex.exact_of_iso iso.symm hΦ
    · have : adj.unit.app (Φ.obj N) = Φ.map (adj'.unit.app N) ≫ θ.inv := by
        rw [← hunit, Category.assoc, θ.hom_inv_id]
        exact (Category.comp_id _).symm
      rw [this]
      have : Mono (Φ.map (adj'.unit.app N)) := Φ.map_mono _
      infer_instance
  · have : Epi (frobAut e' adj' N - 𝟙 _) := h₂
    rw [transportAutSubIdEpi_iff, hsub]
    infer_instance

end Transfer

end Langlands.IsoAlgebra
