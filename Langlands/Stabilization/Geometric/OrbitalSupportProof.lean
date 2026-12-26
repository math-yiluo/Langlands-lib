import Langlands.Stabilization.Geometric.OrbitalSupport
import Langlands.Stabilization.Geometric.TransferRowsProof
import Langlands.Stabilization.Geometric.GeometricExpansionProof

/-! # Change of basis and support on induced geometric domains -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace OrbitalLevis

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    (L : OrbitalLevis A)

private theorem inverse_ind (I : LeviInduction A) (μ : I.M.D.Γ) (p : A.ζ.Part A.V) :
    I.indΓ μ p = ∑ ν ∈ (I.M.D.inverse μ).support, I.M.D.inverse μ ν • I.indΔ ν p := by
  have h : (∑ ν ∈ (I.M.D.inverse μ).support, I.M.D.inverse μ ν • I.M.D.transfer ν) =
      Finsupp.single μ (1 : ℂ) := by
    ext γ
    simpa only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] using
      (transferRows I.M.D).2.2.2.2.1 μ γ
  let t := Finsupp.linearCombination ℂ (fun γ => I.indΓ γ p)
  have he : ∀ ν, t (I.M.D.transfer ν) = I.indΔ ν p := by
    intro ν
    rw [LeviInduction.indΔ]
    rfl
  have hs := congrArg t h
  rw [map_sum] at hs
  simp only [map_smul, he] at hs
  rw [hs]
  simp only [t, Finsupp.linearCombination_single, one_smul]

private theorem ordinary_subset : L.Γ ⊆ L.ΓE := by
  rintro γ (h | ⟨i, μ, hm, hn⟩)
  · exact Or.inl ((coefficientRecursion A.C).2.2.2.2.2.1 h)
  · exact Or.inr ⟨i, μ, (coefficientRecursion (L.levi i).M.C).2.2.2.2.2.1 hm, hn⟩

private theorem stable_eq (hr : ∀ i, (L.levi i).RestrictionLaws) :
    L.Δ = L.ΔE ∩ A.D.Δ := by
  ext δ
  constructor
  · rintro (⟨hd, hs⟩ | ⟨i, ν, ⟨hν, hs⟩, hn⟩)
    · exact ⟨Or.inl hd, hs⟩
    · exact ⟨Or.inr ⟨i, ν, hν, hn⟩, ((hr i).2.2 δ ν hn).mpr hs⟩
  · rintro ⟨hd | ⟨i, ν, hν, hn⟩, hs⟩
    · exact Or.inl ⟨hd, hs⟩
    · exact Or.inr ⟨i, ν, ⟨hν, ((hr i).2.2 δ ν hn).mp hs⟩, hn⟩

private theorem span_le (p : A.ζ.Part A.V) :
    Submodule.span ℂ (L.ordinaryGenerators p) ≤ Submodule.span ℂ (L.extendedGenerators p) := by
  apply Submodule.span_le.mpr
  rintro x (⟨γ, hγ, rfl⟩ | ⟨i, μ, hμ, rfl⟩)
  · have h := (A.D.B p).linearCombination_repr (A.D.A p γ)
    rw [← h, Finsupp.linearCombination_apply, Finsupp.sum]
    apply Submodule.sum_mem
    intro δ hδ
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine Or.inl ⟨δ, Or.inl ⟨⟨p, γ⟩, hγ, ?_⟩, rfl⟩
    exact ne_of_eq_of_ne
      (Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk p)
        ((A.D.B p).repr (A.D.A p γ)) δ) (Finsupp.mem_support_iff.mp hδ)
  · rw [inverse_ind (L.levi i) μ p]
    apply Submodule.sum_mem
    intro ν hν
    apply Submodule.smul_mem
    exact Submodule.subset_span (s := L.extendedGenerators p)
      (Or.inr ⟨i, ν, Or.inl ⟨μ, hμ, Finsupp.mem_support_iff.mp hν⟩, rfl⟩)

private theorem generator {U J : Type*} [AddCommGroup U] [Module ℂ U]
    (B : Module.Basis J ℂ U) (j : J) {S : Set U} {x : U}
    (hx : x ∈ Submodule.span ℂ S) (hn : B.repr x j ≠ 0) :
    ∃ y ∈ S, B.repr y j ≠ 0 := by
  by_contra! h
  have hs : Submodule.span ℂ S ≤ LinearMap.ker (B.coord j) :=
    Submodule.span_le.mpr (fun y hy => h y hy)
  exact hn (hs hx)

private theorem same_index {U J : Type*} [AddCommGroup U] [Module ℂ U]
    (B : Module.Basis J ℂ U) {i j : J} (hn : B.repr (B i) j ≠ 0) : i = j := by
  rw [Module.Basis.repr_self] at hn
  exact Classical.byContradiction fun h => hn (Finsupp.single_eq_of_ne (Ne.symm h))

private theorem ordinary_mem (hi : L.InvariantGenerated) (γ : A.D.Γ)
    (hn : A.C.a γ ≠ 0) : γ ∈ L.Γ := by
  obtain ⟨p, γ⟩ := γ
  have h : (A.D.A p).repr (A.C.invariantBlocks orbital p) γ ≠ 0 := by
    rw [CoefficientFamilies.invariantBlocks, LinearEquiv.apply_symm_apply]
    exact hn
  obtain ⟨x, hx, hne⟩ := generator (A.D.A p) γ (hi p) h
  rcases hx with ⟨j, hj, rfl⟩ | ⟨i, μ, hm, rfl⟩
  · cases same_index _ hne
    exact Or.inl hj
  · exact Or.inr ⟨i, μ, hm, hne⟩

private theorem delta_mem (p : A.ζ.Part A.V) (δ : A.D.delta p) {x : A.D.U p}
    (hx : x ∈ Submodule.span ℂ (L.extendedGenerators p))
    (hn : (A.D.B p).repr x δ ≠ 0) : (⟨p, δ⟩ : A.D.ΔE) ∈ L.ΔE := by
  obtain ⟨y, hy, hne⟩ := generator (A.D.B p) δ hx hn
  rcases hy with ⟨j, hj, rfl⟩ | ⟨i, ν, hν, rfl⟩
  · cases same_index _ hne
    exact Or.inl hj
  · exact Or.inr ⟨i, ν, hν, hne⟩

private theorem gamma_mem (p : A.ζ.Part A.V) (γ : A.D.gamma p) {x : A.D.U p}
    (hx : x ∈ Submodule.span ℂ (L.extendedGenerators p))
    (hn : (A.D.A p).repr x γ ≠ 0) : (⟨p, γ⟩ : A.D.Γ) ∈ L.ΓE := by
  obtain ⟨y, hy, hne⟩ := generator (A.D.A p) γ hx hn
  rcases hy with ⟨δ, hδ, rfl⟩ | ⟨i, ν, hν, rfl⟩
  · refine Or.inl ⟨⟨p, δ⟩, hδ, ?_⟩
    exact ne_of_eq_of_ne
      (Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk p)
        ((A.D.A p).repr (A.D.B p δ)) γ) hne
  · right
    by_contra h
    apply hne
    simp only [LeviInduction.indΔ, map_sum, map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun μ hμ => mul_eq_zero_of_right _ ?_
    exact Classical.byContradiction fun hm =>
      h ⟨i, μ, ⟨ν, hν, Finsupp.mem_support_iff.mp hμ⟩, hm⟩

private theorem residual_mem (hi : L.InvariantGenerated) (hp : L.ProperGenerated) :
    L.ResidualGenerated :=
  fun p => Submodule.sub_mem _ (L.span_le p (hi p)) (hp p)

private theorem covers (hi : L.InvariantGenerated) (hp : L.ProperGenerated) :
    A.C.Covers orbital L.ΓE L.ΔE := by
  refine ⟨fun γ hn => L.ordinary_subset (L.ordinary_mem hi γ hn), ?_, ?_⟩
  · rintro ⟨p, γ⟩ hn
    by_cases h : A.G.toMultipleGroup.IsQuasiSplit
    · have he := ((coefficientRecursion A.C).2.2.2.2.1 h orbital p).1
      change A.C.endoscopicCoordinates orbital p γ ≠ 0 at hn
      rw [he] at hn
      exact L.ordinary_subset (L.ordinary_mem hi ⟨p, γ⟩ hn)
    · apply L.gamma_mem p γ (hp p)
      simpa only [CoefficientFamilies.endoscopicCoordinates, CoefficientFibre.endoscopicCoeff,
        decide_eq_false h, Bool.false_eq_true, ite_false, add_zero] using hn
  · rintro _ ⟨p, δ⟩ hn
    exact L.delta_mem p δ (L.residual_mem hi hp p) hn

end OrbitalLevis

theorem orbitalSupport : OrbitalSupportStatement.{u,v,w,r} := by
  intro F _ _ A L
  refine ⟨fun i => OrbitalLevis.inverse_ind (L.levi i), L.ordinary_subset,
    L.stable_eq, L.span_le, ?_⟩
  intro hi hp
  have hc := L.covers hi hp
  refine ⟨L.residual_mem hi hp, L.ordinary_mem hi, hc, ?_⟩
  intro hs
  obtain ⟨hf, he, hr, forward, reverse⟩ :=
    ((geometricExpansion A.C).1 orbital hs).2.2.2.2.2 L.ΓE L.ΔE hc
  refine ⟨hf, he, hr, ?_, ?_⟩
  · intro hres h
    obtain ⟨ha, hb⟩ := forward (Or.inl rfl)
    refine ⟨ha (fun γ hγ _ => h.1 γ hγ), fun q => hb q ?_⟩
    intro δ hd _ hn
    apply h.2 q δ hd
    rw [L.stable_eq hres]
    exact fun hmem => hn hmem.2
  · intro hres hw hv hspan ha hb
    obtain ⟨ga, gb⟩ := reverse hw hv
    refine ⟨fun γ hγ => ga.mp ha γ hγ trivial, ?_⟩
    intro q δ hd hn
    apply (gb hspan q).mp (hb q) δ hd trivial
    rw [L.stable_eq hres] at hn
    exact fun hmem => hn ⟨hd, hmem⟩

end Langlands.Stabilization.Geometric
