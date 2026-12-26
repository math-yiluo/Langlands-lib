import Langlands.Endoscopy.Generic.SignedCone
import Langlands.Endoscopy.Generic.SignedRankProof
import Langlands.Endoscopy.Generic.SignedGermOrbitsProof
import Langlands.Endoscopy.Generic.NilpotentFiberProof
import Langlands.Endoscopy.Generic.GermOrbitsProof

/-! # Selecting the full nilpotent fiber through the signed shift -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.Distribution Tempered MulAction Set
universe h
namespace SignedCone

private theorem topOrbits {H : Type h} [Group H] {T : Type} [MulAction H T]
    (N : Set T) (d : T → ℕ) (z : T) (hz : z ∈ N)
    (hf : (range (fun v : N => orbit H v.val)).Finite) (hmax : ∀ v, d v ≤ d z) :
    ∃ (O : Type) (_ : Fintype O) (x : O → T) (r : O), x r = z ∧
      (∀ a, x a ∈ N) ∧ (∀ a, d (x a) = d z) ∧ (∀ a b, x a ∈ orbit H (x b) → a = b) ∧
      ∀ v ∈ N, (∀ a, v ∉ orbit H (x a)) → d v < d z := by
  classical
  let L := {v : T // v ∈ N ∧ d v = d z}
  let f : L → Set T := fun v => orbit H v.val
  have ho : (range f).Finite := by
    apply hf.subset
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨v.val,v.property.1⟩,rfl⟩
  let O := range f
  let r : O := ⟨orbit H z,⟨z,hz,rfl⟩,rfl⟩
  let x : O → T := fun a => if a = r then z else a.property.choose.val
  have hx (a : O) : x a ∈ N ∧ d (x a) = d z ∧ orbit H (x a) = a.val := by
    by_cases ha : a = r
    · subst a
      rw [show x r = z from ite_eq_left rfl]
      exact ⟨hz,rfl,rfl⟩
    · rw [show x a = a.property.choose.val from ite_eq_right ha]
      exact ⟨a.property.choose.property.1,a.property.choose.property.2,a.property.choose_spec⟩
  refine ⟨O,ho.fintype,x,r,ite_eq_left rfl,fun a => (hx a).1,fun a => (hx a).2.1,?_,?_⟩
  · intro a b h
    exact Subtype.ext ((hx a).2.2.symm.trans ((orbit_eq_iff.mpr h).trans (hx b).2.2))
  intro v hv h
  refine lt_of_le_of_ne (hmax v) fun he => ?_
  let a : O := ⟨orbit H v,⟨v,hv,he⟩,rfl⟩
  exact h a (orbit_eq_iff.mp (hx a).2.2.symm)

private theorem invariants {F E : Type} [NontriviallyNormedField F]
    [NontriviallyNormedField E] [NormedAlgebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    {H : Type h} [Group H] {T : Type} [AddCommGroup T] [Module F T] [TopologicalSpace T]
    [MulAction H T] {n : ℕ} (ι : H →* GeneralLinear n E) (i : T →ₗ[F] Matrix (Fin n) (Fin n) E)
    (hi : Continuous i) (ha : ∀ j v, i (j • v) = (ι j).val * i v * ((ι j)⁻¹).val) :
    ∃ (b : ℕ) (χ : T → Fin b → F), Continuous χ ∧ (∀ (g : H) v, χ (g • v) = χ v) ∧
      χ ⁻¹' {χ 0} = {v : T | IsNilpotent (i v)} := by
  let G : Subgroup (Matrix (Fin n) (Fin n) E)ˣ := ⊤
  let V : Submodule F (Matrix (Fin n) (Fin n) E) := ⊤
  let _ : MulAction G V :=
    { smul := fun g v => ⟨g.val.val * v.val * (g.val⁻¹).val,Submodule.mem_top⟩
      one_smul := fun v => Subtype.ext (by
        change (1 : Matrix (Fin n) (Fin n) E) * v.val * 1 = v.val
        rw [one_mul,mul_one])
      mul_smul := fun g h v => Subtype.ext (by
        change g.val.val * h.val.val * v.val * ((g.val * h.val)⁻¹).val =
          g.val.val * (h.val.val * v.val * (h.val⁻¹).val) * (g.val⁻¹).val
        rw [mul_inv_rev,Units.val_mul]
        simp only [mul_assoc]) }
  obtain ⟨b,c,hc,hg,he⟩ := nilpotentFiber F G V (fun _ _ => rfl)
  let j : T → V := fun v => ⟨i v,Submodule.mem_top⟩
  refine ⟨b,c ∘ j,hc.comp (hi.subtype_mk _),?_,?_⟩
  · intro g v
    have eq : j (g • v) = (⟨ι g,Subgroup.mem_top _⟩ : G) • j v := Subtype.ext (ha g v)
    rw [Function.comp_apply,eq,hg]
    rfl
  have hj : j 0 = 0 := Subtype.ext (map_zero i)
  ext v
  change c (j v) = c (j 0) ↔ IsNilpotent (i v)
  rw [hj]
  exact Set.ext_iff.mp he (j v)

end SignedCone

open SignedCone JacquetLanglands in
set_option maxHeartbeats 1400000 in
theorem signedCone : SignedConeStatement.{h} := by
  classical
  intro F _ _ _ _ _ E _ _ _ _ _ _ T _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ _ _ ν _
    σ hσ n ι i z he hfix hi hr ha hz N hf hq
  obtain ⟨b,χ,hc,hg,hfibre⟩ := invariants ι i hi.continuous ha
  have hzN : z ∈ N := by
    change IsNilpotent (i z)
    rw [hz]
    exact ⟨n+1,((signedShift σ n).2.1 (n+1)).mpr le_rfl⟩
  obtain ⟨O,fo,x,r,hxr,hx,hd,hdis,hlt⟩ := topOrbits N (signedOrbitDimension i) z hzN hf
    (signedRank σ hσ n i z hi.injective hr hz)
  have hs : ∀ v ∈ N, orbit H v ⊆ N := by
    change χ ⁻¹' {χ 0} = N at hfibre
    rw [← hfibre]
    rintro v hv _ ⟨g,rfl⟩
    exact (hg g v).trans (show χ v = χ 0 from hv)
  have hm := (signedOrbitModulus σ hσ (n+1) ι i he hfix hi hr ha).2
  obtain ⟨R,hR⟩ := hq _ (hx r)
  obtain ⟨Γ,y,hΓ,_,hy,hcov,_,_,hxq,hyq,_,_⟩ :=
    germOrbits F ν x r R N (signedOrbitDimension i z) (signedOrbitDimension i) hf hs hx hd hlt
      (fun v hv => ((hm v).2.2 hv).1) hq hR Unit
  have hyN (j) : y j ∈ N := by
    rw [hcov]
    exact Or.inr (Set.mem_iUnion.mpr ⟨j,mem_orbit_self _⟩)
  have hdata : SignedGermData ν i z Γ r :=
    ⟨x,y,hxr,hdis,fun a => ⟨hx a,(hd a).trans hΓ.symm,hxq a⟩,
      fun j => ⟨hyN j,(hy j).symm,hyq j⟩⟩
  obtain ⟨hreg,hlow,_⟩ := signedGermOrbits ν σ hσ n ι i z he hfix hi hr ha hz Γ r hdata
  refine ⟨b,χ,O,fo,Γ,r,hfibre,hdata,hc,hg,⟨isClosed_singleton.preimage hc,?_⟩,hreg,hlow⟩
  let _ := locallyCompactSpace_of_finiteDimensional F T
  let _ := secondCountableTopology_of_finiteDimensional F T
  let _ := compactOpenExhaustion_of_finiteDimensional F T
  let _ := LocalFieldTopology.totallyDisconnectedSpace F
  let _ : TotallyDisconnectedSpace T :=
    (finiteDimensionalCoordinates F T).toHomeomorph.symm.totallyDisconnectedSpace
  let S := Set.range x ∪ Set.range y
  have hS : S.Finite := (finite_range x).union (finite_range y)
  have hw (v : T) (hv : v ∈ S) : ∃ D : Distribution T,
      D ∈ Set.range Γ.regular ∪ Set.range Γ.lower ∧ OrbitSupport H v D := by
    rcases hv with ⟨a,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨_,Or.inl ⟨a,rfl⟩,(hxq a).descend.1⟩
    · exact ⟨_,Or.inr ⟨j,rfl⟩,(hyq j).descend.1⟩
  choose! L hL using hw
  refine ⟨hS.toFinset,L,?_,?_⟩
  · refine hfibre.trans (hcov.trans ?_)
    simp only [Set.Finite.mem_toFinset,S,Set.biUnion_union,Set.biUnion_range]
  · intro v hv
    obtain ⟨hmem,hsupp,hpush⟩ := hL v (hS.mem_toFinset.mp hv)
    exact ⟨hmem,(support_subset_iff_mem_supportedOn isClosed_closure _).mp hsupp.subset,
      subset_closure.trans hsupp.symm.subset,hpush⟩

end Langlands.Endoscopy.Generic
