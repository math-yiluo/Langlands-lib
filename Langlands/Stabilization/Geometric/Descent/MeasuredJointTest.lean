import Langlands.Stabilization.Geometric.Descent.MeasuredColumnEntry

/-! # One admissible test for two measured presentations -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace Langlands.Stabilization.Geometric.Descent.MeasuredOrbit.Line

open GeometricRange Transfer

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {a : χ.OrbitalClass S}
    {d : RationalFibre q (A.semisimple (A.orbital a))} {p : RationalFibre.BoundedRep K d}
    {X : MeasuredOrbit.{0,0,0,0} p} (L : X.Line e)
    {K' : ∀ i, Levels (G.component i).G} {a' : χ.OrbitalClass S}
    {d' : RationalFibre q (A.semisimple (A.orbital a'))} {p' : RationalFibre.BoundedRep K' d'}
    {Y : MeasuredOrbit.{0,0,0,0} p'} (N : Y.Line e)

/-- Transported ordinary vectors other than the given line, restricted
to the indicated set of ordinary coordinates. -/
def others (E : Set X.D.Γ) : Set (Module.Dual ℂ T.space) :=
  X.R.ordinary '' {b | b.val ∈ E ∧ b ≠ L.index}

theorem others_finite (E : Finset X.D.Γ) : (L.others E).Finite :=
  ((E.finite_toSet.preimage Subtype.val_injective.injOn).subset
    (fun _ h => h.1)).image X.R.ordinary

theorem others_span (hs : A.semisimple e = A.semisimple (A.orbital a)) (E : Set X.D.Γ) :
    L.others E ⊆ Submodule.span ℂ (Set.range (A.partForm e.1)) := by
  have hp : e.1 = (A.orbital a).1 :=
    GlobalCentralTorus.Character.part_eq_of_mem (A.liesOver e) (hs.symm ▸ A.liesOver _)
  rw [hp]
  rintro _ ⟨b,_,rfl⟩
  have hb := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := X.R.ordinary) b)
  rw [X.R.testSpan_iff.mp X.measured.tests] at hb
  exact Submodule.span_mono (Set.image_subset_range _ _) hb

/-- The two complements can be annihilated simultaneously on finite sets
while reading the common line. -/
def Aligned : Prop :=
  A.invariant e ∉ Submodule.span ℂ (L.others Set.univ ∪ N.others Set.univ)

theorem aligned_of_scales (hQ : Q.toMultipleGroup.SimplyConnectedDerived)
    (h : ∀ b, ∃ i, ∃ z : ℂˣ, Y.R.ordinary b = (z : ℂ) • X.R.ordinary i) :
    L.Aligned N := by
  have hsub : Submodule.span ℂ (L.others Set.univ ∪ N.others Set.univ) ≤
      Submodule.span ℂ (X.R.ordinary '' {i | i ≠ L.index}) := by
    apply Submodule.span_le.mpr
    rintro _ (⟨b,hb,rfl⟩|⟨b,hb,rfl⟩)
    · exact Submodule.subset_span ⟨b,hb.2,rfl⟩
    obtain ⟨i,z,hz⟩ := h b
    have hi : i ≠ L.index := by
      rintro rfl
      rw [L.jordan, smul_smul, ← Units.val_mul] at hz
      exact hb.2 (Y.R.unique_scaled_coordinate (p'.components hQ) hz N.jordan).1
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
  intro he
  have hb := Submodule.smul_mem _ (L.scale : ℂ) (hsub he)
  rw [← L.jordan] at hb
  exact (X.R.independent_of_subsingleton (p.components hQ)).notMem_span_image
    (show L.index ∉ {i | i ≠ L.index} from fun h => h rfl) hb

private theorem separate (hv : A.LocalVariation elliptic) (he : A.admissibleΓ e)
    (E : Set (Module.Dual ℂ T.space)) (hf : E.Finite)
    (hs : E ⊆ Submodule.span ℂ (Set.range (A.partForm e.1)))
    (hn : A.invariant e ∉ Submodule.span ℂ E) :
    ∃ f ∈ T.adm, A.invariant e f = 1 ∧ ∀ v ∈ E, v f = 0 := by
  let U := Submodule.span ℂ E
  have : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ hf
  have hd : A.invariant e ∉ U.dualCoannihilator.dualAnnihilator := by
    rwa [Subspace.dualCoannihilator_dualAnnihilator_eq]
  rw [Submodule.mem_dualAnnihilator] at hd
  push Not at hd
  obtain ⟨t,ht,ht'⟩ := hd
  let f := (A.invariant e t)⁻¹ • t
  have hf' : A.invariant e f = 1 := by
    unfold f
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ht']
  have hE (v : ↥E) : ∃ s : Finset (A.gamma e.1), ∀ g : T.space,
      (∀ i ∈ s, A.partForm e.1 i g = 0) → v.val g = 0 :=
    (mem_span_iff_finite_tests _ _).mp (hs v.property)
  choose s H using hE
  let := hf.fintype
  let labels : Finset A.Γ := (Finset.univ.biUnion s).image fun i => ⟨e.1,i⟩
  have allowed := (((localization A).2.2 (χ.weylConstant S)).1 _).mp he
  obtain ⟨_,_,vary⟩ := hv e.1 allowed f
  obtain ⟨g,hg,_,_,h⟩ := vary (insert e labels)
  refine ⟨g,hg,by rw [h e (Finset.mem_insert_self _ _), ite_eq_left rfl, hf'], ?_⟩
  intro v hv
  have hz : v (g - f) = 0 := by
    apply H ⟨v,hv⟩
    intro i hi
    have hi' : (⟨e.1,i⟩ : A.Γ) ∈ labels :=
      Finset.mem_image.mpr ⟨i,Finset.mem_biUnion.mpr ⟨⟨v,hv⟩,Finset.mem_univ _,hi⟩,rfl⟩
    rw [map_sub, DistributionBasis.partForm, h _ (Finset.mem_insert_of_mem hi'), ite_eq_left rfl,
      sub_self]
  rw [map_sub, sub_eq_zero] at hz
  rw [hz]
  unfold f
  rw [map_smul,
    (Submodule.mem_dualCoannihilator t).mp ht v (Submodule.subset_span hv), smul_zero]

/-- The finite rows may be unrelated and may use different measures. -/
theorem joint (hv : A.LocalVariation elliptic) (he : A.admissibleΓ e)
    (hs : A.semisimple e = A.semisimple (A.orbital a))
    (hs' : A.semisimple e = A.semisimple (A.orbital a'))
    (hl : L.Aligned N) (E : Finset X.D.Γ) (E' : Finset Y.D.Γ) :
    ∃ f ∈ T.adm, A.invariant e f = 1 ∧ (∀ v ∈ L.others E, v f = 0) ∧
      ∀ v ∈ N.others E', v f = 0 := by
  have hm : L.others E ∪ N.others E' ⊆ L.others Set.univ ∪ N.others Set.univ := by
    rintro _ (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · exact .inl ⟨i,⟨Set.mem_univ _,hi.2⟩,rfl⟩
    · exact .inr ⟨i,⟨Set.mem_univ _,hi.2⟩,rfl⟩
  obtain ⟨f,hf,h1,h0⟩ := separate hv he _ ((L.others_finite E).union (N.others_finite E'))
    (Set.union_subset (L.others_span hs E) (N.others_span hs' E'))
    (fun h => hl (Submodule.span_mono hm h))
  exact ⟨f,hf,h1,fun v h => h0 v (.inl h),fun v h => h0 v (.inr h)⟩

end Langlands.Stabilization.Geometric.Descent.MeasuredOrbit.Line
