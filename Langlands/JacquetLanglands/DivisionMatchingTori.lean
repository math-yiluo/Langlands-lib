import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.OrdinaryWeylOrbit
import Langlands.JacquetLanglands.DivisionMatchingCentralizers
import Langlands.JacquetLanglands.DivisionUnits
import Mathlib.Topology.Algebra.Group.Units

/-! # Continuous centralizer identifications for matching tori -/

noncomputable section

namespace Langlands.JacquetLanglands

open BaseChange CentralSimple TraceFormula _root_.Topology _root_.Polynomial

universe u

section Units

variable {F K A : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [Field K] [Algebra F K] [TopologicalSpace K] [IsModuleTopology F K]
  [IsTopologicalRing K] [T2Space K]
  [Ring A] [Nontrivial A] [Algebra F A] [TopologicalSpace A] [T2Space A] [IsModuleTopology F A]

private abbrev centralizer (g : Aˣ) := twistedCentralizer (MonoidHom.id Aˣ) g

omit [TopologicalSpace F] [IsTopologicalRing F] [Nontrivial A] [TopologicalSpace A] [T2Space A]
  [IsModuleTopology F A] in
private theorem mem_centralizer_iff (g x : Aˣ) :
    x ∈ centralizer g ↔ x.val ∈ (unitAdjointDefect (F := F) g).ker := by
  rw [centralizer, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
    mem_ker_unitAdjointDefect, commute_iff_eq, ← Units.val_mul, ← Units.val_mul, Units.val_inj]

private def fieldUnitsCentralizer (j : K →ₐ[F] A) (g : Aˣ)
    (h : j.toLinearMap.range = (unitAdjointDefect (F := F) g).ker) :
    Kˣ ≃ₜ* centralizer g := by
  let m := Units.map j.toMonoidHom
  have hmem (a : Kˣ) : m a ∈ centralizer g := by
    apply (mem_centralizer_iff (F := F) g (m a)).mpr
    rw [← h]
    exact ⟨a.val, rfl⟩
  let f := m.codRestrict (centralizer g) hmem
  let hr := j.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr j.injective)
  let r := hr.choose
  have hleft : Function.LeftInverse r j := LinearMap.congr_fun hr.choose_spec
  have : ContinuousAdd A := IsModuleTopology.toContinuousAdd F A
  have hj : IsClosedEmbedding j :=
    hleft.isClosedEmbedding (IsModuleTopology.continuous_of_linearMap r)
      (IsModuleTopology.continuous_of_linearMap j.toLinearMap)
  have hm : IsClosedEmbedding m := hj.units_map (f := j.toMonoidHom)
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => hm.injective (congrArg Subtype.val hab), ?_⟩
    intro x
    have hx := (mem_centralizer_iff (F := F) g x.val).mp x.property
    rw [← h] at hx
    obtain ⟨a, ha⟩ := hx
    have hne : a ≠ 0 := by
      intro hzero
      subst a
      exact x.val.ne_zero (ha.symm.trans (map_zero _))
    exact ⟨Units.mk0 a hne, Subtype.ext (Units.ext ha)⟩
  let e := MulEquiv.ofBijective f hf
  have he : IsInducing e := IsInducing.subtypeVal.of_comp_iff.mp hm.isInducing
  exact
    { toMulEquiv := e
      continuous_toFun := he.continuous
      continuous_invFun := (e.toEquiv.toHomeomorphOfIsInducing he).continuous_invFun }

end Units

section Correspondence

variable {F D : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
  [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D] {n : ℕ}

/-- The corresponding centralizers are isomorphic as topological groups. The
isomorphism takes the distinguished unit to its match and it matches every
regular semisimple unit on that torus. Each image has the same centralizer. -/
theorem exists_divisionCentralizerEquiv {g : GeneralLinear n F} {z : Dˣ}
    (hz : Corresponds F D g z) :
    ∃ e : glCentralizer g ≃ₜ* divisionCentralizer z,
      (e ⟨g, self_mem_glCentralizer g⟩).val = z ∧
      ∀ t : glCentralizer g, IsRegularSemisimple t.val →
        Corresponds F D t.val (e t).val ∧
          divisionCentralizer (e t).val = divisionCentralizer z := by
  let P := g.val.charpoly
  let K := AdjoinRoot P
  have : Fact (Irreducible P) := ⟨hz.1.2⟩
  have : FiniteDimensional F K := (AdjoinRoot.powerBasis g.val.charpoly_monic.ne_zero).finite
  let : TopologicalSpace K := moduleTopology F K
  have : IsModuleTopology F K := ⟨rfl⟩
  have : IsTopologicalRing K := IsModuleTopology.isTopologicalRing F K
  have : T2Space K := (finiteAlgebraTopology F K).1
  have : T2Space F := LocalFieldTopology.t2Space F
  have : T2Space D := t2Space F D
  have : NeZero n := ⟨by rw [hz.eq_reducedDegree]; exact (reducedDegree_pos F D).ne'⟩
  have : IsModuleTopology F (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  obtain ⟨j, j', hj, hj', hrange, hrange'⟩ := exists_matched_field_embeddings hz
  let e := fieldUnitsCentralizer j g hrange
  let e' := fieldUnitsCentralizer j' z hrange'
  let φ := e.symm.trans e'
  have hroot : (AdjoinRoot.root P : K) ≠ 0 := by
    intro h0
    exact g.ne_zero (hj.symm.trans (h0 ▸ map_zero j))
  let a₀ : Kˣ := Units.mk0 (AdjoinRoot.root P) hroot
  have he₀ : e a₀ = ⟨g, self_mem_glCentralizer g⟩ :=
    Subtype.ext (Units.ext hj)
  have he₀' : (e' a₀).val = z := Units.ext hj'
  refine ⟨φ, ?_, ?_⟩
  · rw [← he₀]
    exact (congrArg (fun a => (e' a).val) (e.symm_apply_apply a₀)).trans he₀'
  · intro t ht
    obtain ⟨a, rfl⟩ := e.surjective t
    have hφ : φ (e a) = e' a := by
      change e' (e.symm (e a)) = e' a
      rw [e.symm_apply_apply]
    rw [hφ]
    have hpol : (e a).val.val.charpoly = reducedCharpoly F D (e' a).val.val :=
      charpoly_eq_reducedCharpoly_of_root_embeddings hz j j' hj hj' a.val
    have hc : Corresponds F D (e a).val (e' a).val := by
      refine (corresponds_iff F D _ _).mpr ⟨ht, ?_, hpol⟩
      unfold IsRegular
      rw [← hpol]
      exact ht
    refine ⟨hc, ?_⟩
    have hd : Module.finrank F K = n := by
      rw [(AdjoinRoot.powerBasis g.val.charpoly_monic.ne_zero).finrank]
      change g.val.charpoly.natDegree = n
      simp
    have hr := range_eq_ker_unitAdjointDefect_of_finrank j' (e' a).val a.val rfl
      (hd.trans (division_adjointDefect_of_corresponds hc).2.1.symm)
    ext x
    rw [mem_centralizer_iff (F := F), mem_centralizer_iff (F := F), ← hr, hrange']

end Correspondence

end Langlands.JacquetLanglands
