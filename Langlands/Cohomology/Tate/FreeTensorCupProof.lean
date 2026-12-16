import Langlands.Cohomology.Tate.FreeTensorCupStatement
import Langlands.Cohomology.Tate.TateTheoremProof
import Langlands.Cohomology.Tate.FreeTensorCohomologicalTrivialityProof

/-!
# Tate–Nakayama with a free tensor factor

We compare maps on each Sylow subgroup after tensoring with a flat coefficient.
Two shifts in the first cup variable reduce the degree-two assertion to this comparison.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory TensorProduct

namespace Langlands.Tate

set_option backward.isDefEq.respectTransparency false

attribute [-instance] ULift.module

namespace FreeTensor

open Comparison TateTheorem

variable {G : Type u} [Group G] [Fintype G]

/-- For a finite `p`-group, the three consecutive comparison conditions imply
bijectivity in all degrees after tensoring with a flat integral coefficient. -/
lemma pGroup_tensor_comparison {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    {X Y : Rep.{u} IntegralScalar.{u} G} (f : X ⟶ Y)
    (D : Rep.{u} IntegralScalar.{u} G) [Module.Flat IntegralScalar.{u} D] (m : ℤ)
    (hs : Function.Surjective ((tateCohomologyFunctor m).map f))
    (hb : Function.Bijective ((tateCohomologyFunctor (m + 1)).map f))
    (hi : Function.Injective ((tateCohomologyFunctor (m + 2)).map f)) (n : ℤ) :
    Function.Bijective ((tateCohomologyFunctor n).map ((MonoidalCategory.tensorRight D).map f)) := by
  let I := coinduced X
  let θ : X ⟶ Y ⊞ I := biprod.lift f (coinducedEmbedding X)
  have : Mono θ := by
    have : Mono (θ ≫ biprod.snd) := by
      rw [biprod.lift_snd]
      infer_instance
    exact mono_of_mono θ biprod.snd
  let S := ShortComplex.mk θ (cokernel.π θ) (cokernel.condition θ)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel θ }
  let π : Y ⊞ I ⟶ Y := biprod.fst
  have hθ : θ ≫ π = f := biprod.lift_fst _ _
  have hsum : π ≫ biprod.inl + biprod.snd ≫ biprod.inr = 𝟙 _ := biprod.total
  have hiff (k : ℤ) :
      (Function.Surjective ((tateCohomologyFunctor k).map f) ↔
        Function.Surjective ((tateCohomologyFunctor k).map θ)) ∧
      (Function.Injective ((tateCohomologyFunctor k).map f) ↔
        Function.Injective ((tateCohomologyFunctor k).map θ)) := by
    have : IsIso ((tateCohomologyFunctor k).map π) :=
      isIso_map_of_split π biprod.inl biprod.snd biprod.inr biprod.inl_fst hsum k
        (coinduced_tate_isZero X k)
    rw [← hθ]
    exact surjective_injective_iff θ π k
  have hz : ∀ k : ℤ, IsZero (tateCohomology S.X₃ k) := by
    apply pGroupTateVanishing p Fact.out G hG S.X₃ m
    · exact cokernel_isZero hS m ((ModuleCat.epi_iff_surjective _).mpr ((hiff m).1.mp hs))
        ((ModuleCat.mono_iff_injective _).mpr ((hiff (m + 1)).2.mp hb.1))
    · refine cokernel_isZero hS (m + 1)
        ((ModuleCat.epi_iff_surjective _).mpr ((hiff (m + 1)).1.mp hb.2)) ?_
      rw [show m + 1 + 1 = m + 2 by ring]
      exact (ModuleCat.mono_iff_injective _).mpr ((hiff (m + 2)).2.mp hi)
  let F := MonoidalCategory.tensorRight D
  have hθD := bijective_of_isZero (flat_tensorRight_shortExact S hS D)
    (pGroup_tensor_isZero hG S.X₃ D hz) n
  have hπD : IsIso ((tateCohomologyFunctor n).map (F.map π)) :=
    isIso_map_of_split (F.map π) (F.map biprod.inl) (F.map biprod.snd) (F.map biprod.inr)
      (by rw [← Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id])
      (by rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add, hsum,
        CategoryTheory.Functor.map_id]) n (coinducedTensor_tate_isZero X D n)
  have h := surjective_injective_iff (F.map θ) (F.map π) n
  rw [← Functor.map_comp, hθ] at h
  exact ⟨h.2.mpr hθD.1, h.1.mpr hθD.2⟩

/-- The Sylow comparison criterion still gives bijections after tensoring on the right
with a flat coefficient. -/
lemma tensor_comparison {X Y : Rep.{u} IntegralScalar.{u} G} (f : X ⟶ Y)
    (D : Rep.{u} IntegralScalar.{u} G) [Module.Flat IntegralScalar.{u} D]
    (h : ∀ (p : ℕ), p.Prime → ∀ (P : Sylow p G) [Fintype P.1], ∃ m : ℤ,
      Function.Surjective
          ((tateCohomologyFunctor m).map ((Rep.resFunctor P.1.subtype).map f)) ∧
        Function.Bijective
          ((tateCohomologyFunctor (m + 1)).map ((Rep.resFunctor P.1.subtype).map f)) ∧
        Function.Injective
          ((tateCohomologyFunctor (m + 2)).map ((Rep.resFunctor P.1.subtype).map f)))
    (n : ℤ) :
    Function.Bijective ((tateCohomologyFunctor n).map ((MonoidalCategory.tensorRight D).map f)) := by
  refine tateComparison G _ _ _ (fun p hp P _ => ?_) n
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, hs, hb, hi⟩ := h p hp P
  have hP := pGroup_tensor_comparison P.isPGroup' ((Rep.resFunctor P.1.subtype).map f)
    (Rep.res P.1.subtype D) m hs hb hi
  exact ⟨m, (hP m).2, hP (m + 1), (hP (m + 2)).1⟩

omit [Fintype G] in
/-- After the canonical identification `D ≅ R ⊗ D`, the right tensor of a coefficient
map sending `1` to `α` sends `d` to `α ⊗ d`. -/
lemma tensorInvariantLeft_eq {R : Type u} [CommRing R] (E D : Rep.{u} R G)
    (α : E.ρ.invariants) (f : Rep.trivial R G R ⟶ E) (hf : f.hom (1 : R) = (α : E)) :
    tensorInvariantLeft E D α = (λ_ D).inv ≫ (MonoidalCategory.tensorRight D).map f := by
  ext d
  change (α : E) ⊗ₜ[R] d = f.hom (1 : R) ⊗ₜ[R] d
  rw [hf]

/-- On each subgroup the class of `1` maps, through the two restricted shifts, to the
ordinary restriction of the degree-two class. This gives bijectivity in degree zero. -/
lemma restricted_zero_bijective (A : Rep.{u} IntegralScalar.{u} G)
    (a : groupCohomology A 2) (ha : IsTateClass A a)
    (α : (shiftUp (shiftUp A)).ρ.invariants)
    (hα : ((TateCohomology.isoGroupCohomology 2).app A).hom
      ((shiftUpIso A 1).hom ((shiftUpIso (shiftUp A) 0).hom (zeroClass _ α))) = a)
    (f : Rep.trivial IntegralScalar.{u} G IntegralScalar.{u} ⟶ shiftUp (shiftUp A))
    (hf : f.hom (1 : IntegralScalar.{u}) = (α : shiftUp (shiftUp A)))
    (S : Subgroup G) [Fintype S] :
    Function.Bijective ((tateCohomologyFunctor 0).map ((Rep.resFunctor S.subtype).map f)) := by
  let _ : Fintype (G ⧸ S) := Fintype.ofFinite _
  let T := Rep.trivial IntegralScalar.{u} G IntegralScalar.{u}
  let Ψ : tateCohomology (Rep.res S.subtype (shiftUp (shiftUp A))) 0 ≃ₗ[IntegralScalar.{u}]
      groupCohomology (Rep.res S.subtype A) 2 :=
    ((restrictedShiftUpIso S (shiftUp A) 0).toLinearEquiv.trans
      (restrictedShiftUpIso S A 1).toLinearEquiv).trans
      ((TateCohomology.isoGroupCohomology 2).app (Rep.res S.subtype A)).toLinearEquiv
  have h1 : (1 : IntegralScalar.{u}) ∈ (Rep.res S.subtype T).ρ.invariants :=
    (Representation.mem_invariants _ _).mpr fun _ => rfl
  let z := zeroClass (Rep.res S.subtype T) ⟨1, h1⟩
  let aS := (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2).hom a
  have hz : (tateCohomologyFunctor 0).map ((Rep.resFunctor S.subtype).map f) z =
      restrictionZero S (shiftUp (shiftUp A)) (zeroClass _ α) := by
    unfold z
    rw [restrictionZero_zeroClass, zeroClass_naturality]
    congr 1
    exact Subtype.ext hf
  have himage : Ψ ((tateCohomologyFunctor 0).map ((Rep.resFunctor S.subtype).map f) z) = aS := by
    rw [hz]
    change ((TateCohomology.isoGroupCohomology 2).app (Rep.res S.subtype A)).hom
      ((restrictedShiftUpIso S A 1).hom ((restrictedShiftUpIso S (shiftUp A) 0).hom
        (restrictionZero S (shiftUp (shiftUp A)) (zeroClass _ α)))) = _
    rw [← restriction_two_shiftUp, restriction_two_apply, Iso.inv_hom_id_apply, hα]
  obtain ⟨_, horder, hgen⟩ := ha S
  have htop : AddSubgroup.zmultiples aS = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨m, hm⟩ := hgen y
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, hm.symm⟩
  refine bijective_zero_of_generator ((Rep.resFunctor S.subtype).map f)
    Ψ.toLinearMap.toAddMonoidHom Ψ.injective z (zeroClass_trivial_multiple S.subtype h1) ?_ ?_
  · change AddSubgroup.zmultiples (Ψ _) = ⊤
    rwa [himage]
  · change addOrderOf aS = Nat.card S at horder
    rwa [← Nat.card_zmultiples, htop, AddSubgroup.card_top] at horder

/-- The invariant representing a twice shifted Tate class induces a bijection on Tate
cohomology by tensoring on the left. -/
lemma shifted_invariant_bijective (A D : Rep.{u} IntegralScalar.{u} G)
    [Module.Flat IntegralScalar.{u} D] (a : groupCohomology A 2) (ha : IsTateClass A a)
    (α : (shiftUp (shiftUp A)).ρ.invariants)
    (hα : ((TateCohomology.isoGroupCohomology 2).app A).hom
      ((shiftUpIso A 1).hom ((shiftUpIso (shiftUp A) 0).hom (zeroClass _ α))) = a) (n : ℤ) :
    Function.Bijective ((tateCohomologyFunctor n).map (tensorInvariantLeft _ D α)) := by
  let E := shiftUp (shiftUp A)
  let T := Rep.trivial IntegralScalar.{u} G IntegralScalar.{u}
  let f : T ⟶ E := tensorInvariantLeft E T α ≫ (ρ_ E).hom
  have hf : f.hom (1 : IntegralScalar.{u}) = (α : E) := by
    change TensorProduct.rid IntegralScalar.{u} E
      ((α : E) ⊗ₜ[IntegralScalar.{u}] (1 : IntegralScalar.{u})) = _
    rw [TensorProduct.rid_tmul, one_smul]
  have hbij : Function.Bijective
      ((tateCohomologyFunctor n).map ((MonoidalCategory.tensorRight D).map f)) := by
    refine tensor_comparison f D (fun p hp P _ => ?_) n
    refine ⟨-1, ?_, ?_, ?_⟩
    · have hsub : Subsingleton (tateCohomology (Rep.res P.1.subtype E) (-1)) :=
        @Equiv.subsingleton _ _ (restrictedShiftUpIso P.1 (shiftUp A) (-1) ≪≫
          tateDegreeIso _ (show (-1 : ℤ) + 1 = 0 by norm_num) ≪≫
          restrictedShiftUpIso P.1 A 0 ≪≫
          (TateCohomology.isoGroupCohomology 1).app (Rep.res P.1.subtype A)).toLinearEquiv.toEquiv
          (ModuleCat.isZero_iff_subsingleton.mp (ha P.1).1)
      exact fun w => ⟨0, @Subsingleton.elim _ hsub _ w⟩
    · rw [show (-1 : ℤ) + 1 = 0 by norm_num]
      exact restricted_zero_bijective A a ha α hα f hf P.1
    · rw [show (-1 : ℤ) + 2 = 1 by norm_num]
      have : (Rep.res P.1.subtype T).IsTrivial := ⟨fun _ => rfl⟩
      have hsub : Subsingleton (tateCohomology (Rep.res P.1.subtype T) 1) :=
        @Equiv.subsingleton _ _ ((TateCohomology.isoGroupCohomology 1).app
          (Rep.res P.1.subtype T) ≪≫
            groupCohomology.H1IsoOfIsTrivial (Rep.res P.1.subtype T)).toLinearEquiv.toEquiv
          (integral_addMonoidHom_subsingleton P.1)
      exact fun v w _ => @Subsingleton.elim _ hsub v w
  rw [tensorInvariantLeft_eq E D α f hf, Functor.map_comp]
  exact hbij.comp (bijective_hom ((tateCohomologyFunctor n).mapIso (λ_ D).symm))

end FreeTensor

open FreeTensor TateTheorem in
/-- Left cup product by a Tate class is bijective in every integer degree for any
integral representation whose underlying module is free. -/
theorem freeTensorCup : FreeTensorCupStatement.{u} := by
  intro G _ _ A D hfree a ha n
  have hfree' : Module.Free IntegralScalar.{u} D := by
    have hm := integralModule_eq (ULift.module : Module IntegralScalar.{u} D) D.hV2
    exact hm ▸ hfree
  let : Module.Flat IntegralScalar.{u} D := Module.Flat.of_free
  obtain ⟨b, hb⟩ : ∃ b : tateCohomology (shiftUp A) 1, (shiftUpIso A 1).hom b =
      ((TateCohomology.isoGroupCohomology 2).app A).inv a :=
    ⟨_, Iso.inv_hom_id_apply _ _⟩
  obtain ⟨c, rfl⟩ : ∃ c : tateCohomology (shiftUp (shiftUp A)) 0,
      (shiftUpIso (shiftUp A) 0).hom c = b := ⟨_, Iso.inv_hom_id_apply _ _⟩
  obtain ⟨α, rfl⟩ := zeroClass_surjective _ c
  have hα := shifted_invariant_bijective A D a ha α (by rw [hb, Iso.inv_hom_id_apply]) n
  have h₀ := tensorCup_zeroClass_bijective _ D n α hα
  have h₁ := tensorCup_shiftUp_bijective (shiftUp A) D 0 n _ h₀
  unfold tensorH2Cup
  rw [← hb]
  exact tensorCup_shiftUp_bijective A D 1 n _ h₁

end Langlands.Tate
