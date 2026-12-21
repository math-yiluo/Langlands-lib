import Langlands.Geometry.Perverse.LisseRealization
import WeilConjectures.WeilSheaf.WeilDescent
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyIrreducible
import WeilConjectures.WeilSheaf.TateTwistCohomology

/-! # Irreducibility of the canonical Weil realization -/

universe u

open AlgebraicGeometry CategoryTheory PreGaloisCategory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme.FiniteEtale
open AlgebraicGeometry.FrobeniusBasePoint AlgebraicGeometry.WeilSheaf
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

private theorem irreducible_dense_restriction {K P W E : Type*} [Field K]
    [TopologicalSpace K] [T2Space K] [Group P] [TopologicalSpace P] [Group W]
    [AddCommGroup E] [Module K E] {ρ : Representation K P E} (hirr : ρ.IsIrreducible)
    (hc : ∀ (φ : Module.Dual K E) (v : E), Continuous fun g ↦ φ (ρ g v))
    (f : W →* P) (hf : DenseRange f) : Representation.IsIrreducible (ρ.comp f) := by
  obtain ⟨hnt, h⟩ := Representation.isIrreducible_iff.mp hirr
  refine Representation.isIrreducible_iff.mpr ⟨hnt, fun U hU ↦ h U ?_⟩
  intro g v hv
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).mp
  intro φ hφ
  exact congrFun (hf.equalizer (hc φ v) (continuous_const (y := (0 : K)))
    (funext fun w ↦ (U.mem_dualAnnihilator φ).mp hφ _ (hU w v hv))) g

private theorem lisseRealizationConnected {k : Type u} [Field k] [Finite k]
    {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] {V : Scheme.{u}}
    [V.Over (Spec (.of k))] [IsAffine V] [IrreducibleSpace V]
    [Smooth (V ↘ Spec (.of k))] [GeometricallyConnected (V ↘ Spec (.of k))]
    [IsSeparated (V ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
    [QuasiCompact (V ↘ Spec (.of k))] {H : AdicSheaf ℓ V} (hH : IsIrreducibleAdicLocalSystem H) :
    (geometricFiberPullback (k₀ := k) hH.1).IsIrreducibleLisse := by
  have : ConnectedSpace (V ↘ Spec (.of k)).geometricFiber := connectedSpace_geometricFiber
  have : Smooth (V ↘ Spec (.of k)).geometricFiberToAlgebraicClosure :=
    inferInstanceAs (Smooth (Limits.pullback.snd (V ↘ Spec (.of k))
      (Scheme.specAlgebraicClosure k).hom))
  have := IsRegular.of_smooth (V ↘ Spec (.of k)).geometricFiberToAlgebraicClosure
  have := IsRegular.of_smooth (V ↘ Spec (.of k))
  have := LocallyOfFiniteType.isLocallyNoetherian (V ↘ Spec (.of k))
  obtain ⟨t, ht⟩ :=
    (V ↘ Spec (.of k)).geometricFiberToAlgebraicClosure.exists_comp_eq_id_of_isAlgClosed
  let B : FrobeniusBasePoint k V := ⟨t, (nonempty_iso_of_fiberFunctor _ _).some⟩
  have hM := universalLisseMonodromy_isEquivalenceAt ℓ (V ↘ Spec (.of k)).geometricFiber k B.t
  have hM₀ := universalLisseMonodromy_isEquivalenceAt ℓ V k
    (B.t ≫ (V ↘ Spec (.of k)).geometricFiberProj)
  have hc := isCompatible_universalLisseMonodromy ℓ k (Y := V) (V ↘ Spec (.of k)).geometricFiberProj
  have hF : (geometricFiberPullback (k₀ := k) hH.1).IsLisse := isLisse_geometricFiberPullback hH.1
  have hr := irreducible_dense_restriction
    ((hM₀.isIrreducibleAdicLocalSystem_iff ⟨H, hH.1⟩).mp hH) (hM₀.continuous_rep _)
    B.arithHom (B.denseRange_arithHom ht)
  apply B.weilData.isIrreducibleLisse_of_isIrreducible_fundamentalRep _ hM hF
  let e := B.pullbackStalkEquiv hF hH.1 (geometricFiberPullbackCarrierIso hH.1)
  refine Representation.IsIrreducible.of_linearEquiv (ρ :=
    ((universalLisseMonodromy ℓ V k).rep (B.t ≫ (V ↘ Spec (.of k)).geometricFiberProj)
      ⟨H, hH.1⟩).comp B.arithHom) e.symm ?_
  intro w v
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  have hw := B.pullbackStalkEquiv_fundamentalRep _ _ hc hF hH.1
    (geometricFiberPullbackCarrierIso hH.1) (adicFrobStr_geometricFiberPullback hH.1) w (e.symm v)
  exact (hw.trans (congrArg _ (e.apply_symm_apply v))).symm

private noncomputable def untwistOne {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] {V : Scheme.{u}} [V.Over (Spec (.of k))]
    (F : WeilSheaf k ℓ V) : F.constantTwist 1 ≅ F :=
  ObjectProperty.isoMk _ (constantTwistObjIso F 1 ≪≫ ProEtaleWeilSheaf.constantTwistOneObjIso _)

private theorem reflectConstantField {k k' : Type u} [Field k] [Field k'] [Finite k]
    [Finite k'] [Algebra k k'] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar k' ≠ ℓ)] {V : Scheme.{u}} [V.Over (Spec (.of k))] [V.Over (Spec (.of k'))]
    [LocallyOfFiniteType (V ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k'))]
    (hc : (V ↘ Spec (.of k')) ≫ Spec.map (CommRingCat.ofHom (algebraMap k k')) = V ↘ Spec (.of k))
    {m : ℕ} (hm : Module.finrank k k' = m + 1) {H : AdicSheaf ℓ V} (hH : IsIrreducibleAdicLocalSystem H)
    (h : (geometricFiberPullback (k₀ := k') hH.1).IsIrreducibleLisse) :
    (geometricFiberPullback (k₀ := k) hH.1).IsIrreducibleLisse := by
  let P := constantFieldFunctor (l := ℓ) hc hm
  let F := geometricFiberPullback (k₀ := k) hH.1
  let F' := geometricFiberPullback (k₀ := k') hH.1
  have e : P.obj F ≅ F' := by
    have e₀ := constantFieldFunctorObjConstantTwistIso hc hm hH.1 1
    rw [one_pow] at e₀
    exact (P.mapIso (untwistOne F)).symm ≪≫ e₀ ≪≫ untwistOne F'
  obtain ⟨-, hn, hs⟩ := h
  refine ⟨isLisse_geometricFiberPullback hH.1, fun hz ↦ hn ?_, fun G i hi hG ↦ ?_⟩
  · exact (P.map_isZero hz).of_iso e.symm
  · have : Mono i.hom :=
      @Functor.map_mono _ _ _ _ (WeilSheaf.objectProperty k ℓ V).ι _ _ _ i hi
    have : Mono (P.map i) := (WeilSheaf.objectProperty k' ℓ V).ι.mono_of_mono_map
      ((ProEtaleWeilSheaf.constantFieldFunctor ℓ hc hm).map_mono i.hom)
    rcases hs (P.obj G) (P.map i ≫ e.hom) inferInstance (hG.upperStar _) with hz | he
    · left
      rw [IsZero.iff_id_eq_zero] at hz ⊢
      exact P.map_injective (by simpa using hz)
    · right
      have : IsIso (P.map i) := IsIso.of_isIso_comp_right (P.map i) e.hom
      exact isIso_of_reflects_iso i P

/-- Irreducible arithmetic local systems remain irreducible among lisse Weil sheaves. -/
theorem lisseRealization : LisseRealizationStatement.{u} := by
  intro k _ _ ℓ _ _ V _ _ _ _ _ _ _ H hH
  obtain ⟨k', _, _, _, c, hc, _, _⟩ := exists_constantField_of_smooth (V ↘ Spec (.of k))
  let : V.Over (Spec (.of k')) := ⟨c⟩
  have : Fact (ringChar k' ≠ ℓ) := ⟨by rw [← Algebra.ringChar_eq k k']; exact Fact.out⟩
  have : Smooth (V ↘ Spec (.of k')) := inferInstanceAs (Smooth c)
  have : GeometricallyConnected (V ↘ Spec (.of k')) := inferInstanceAs (GeometricallyConnected c)
  have : IsSeparated (V ↘ Spec (.of k')) := inferInstanceAs (IsSeparated c)
  have : QuasiCompact (V ↘ Spec (.of k')) := inferInstanceAs (QuasiCompact c)
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank k k' = m + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos Module.finrank_pos).symm⟩
  exact reflectConstantField hc hm hH (lisseRealizationConnected (k := k') hH)

end Langlands.Geometry.Perverse
