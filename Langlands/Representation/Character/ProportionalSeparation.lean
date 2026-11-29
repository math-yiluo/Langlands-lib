import Langlands.Representation.Character.SeparationProof

/-!
# Proportional characters of irreducible admissible representations

An irreducible admissible representation of a totally disconnected locally compact group has
a nonzero distribution character, and two irreducible admissible representations whose
distribution characters satisfy `b · Θ_ρ = a · Θ_σ` with `a ≠ 0` are equivalent. The proofs
are those of `CharacterSeparation.nonempty_equiv_of_distribution_eq` (Bernstein–Zelevinsky
1976, Corollary 2.20), with the Jacobson density theorem applied to proportional traces.
-/

noncomputable section

namespace Langlands

open MeasureTheory HarmonicAnalysis

namespace CharacterSeparation

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module A M] [IsScalarTower ℂ A M]
variable {N : Type*} [AddCommGroup N] [Module ℂ N] [Module A N] [IsScalarTower ℂ A N]

/-- Two simple modules, finite-dimensional over `ℂ`, whose traces satisfy
`b · tr_M = a · tr_N` with `a ≠ 0` are isomorphic. At `1` the identity gives `b ≠ 0`;
otherwise the Jacobson density theorem for the semisimple module `M × N` gives an element
acting as the identity on `M` and as zero on `N`, so that `b · dim M = 0`. -/
theorem nonempty_linearEquiv_of_trace_proportional [FiniteDimensional ℂ M]
    [FiniteDimensional ℂ N] [IsSimpleModule A M] [IsSimpleModule A N] {a b : ℂ} (ha : a ≠ 0)
    (h : ∀ r : A, b * LinearMap.trace ℂ M (DistribSMul.toLinearMap ℂ M r) =
      a * LinearMap.trace ℂ N (DistribSMul.toLinearMap ℂ N r)) :
    Nonempty (M ≃ₗ[A] N) := by
  have : Nontrivial M := IsSimpleModule.nontrivial A M
  have : Nontrivial N := IsSimpleModule.nontrivial A N
  have honeM : DistribSMul.toLinearMap ℂ M (1 : A) = LinearMap.id := by
    ext x
    simp
  have honeN : DistribSMul.toLinearMap ℂ N (1 : A) = LinearMap.id := by
    ext x
    simp
  have hb : b ≠ 0 := by
    intro hb
    have h1 := h 1
    rw [honeM, honeN, LinearMap.trace_id, LinearMap.trace_id, hb, zero_mul] at h1
    exact (Module.finrank_pos (R := ℂ) (M := N)).ne'
      (by exact_mod_cast (mul_eq_zero.mp h1.symm).resolve_left ha)
  by_contra hne
  have hMN : ∀ f : M →ₗ[A] N, f = 0 := fun f =>
    f.bijective_or_eq_zero.resolve_left fun hf => hne ⟨LinearEquiv.ofBijective f hf⟩
  have hNM : ∀ f : N →ₗ[A] M, f = 0 := fun f =>
    f.bijective_or_eq_zero.resolve_left fun hf => hne ⟨(LinearEquiv.ofBijective f hf).symm⟩
  have hsemi : IsSemisimpleModule A (M × N) := by
    have hsup := IsSemisimpleModule.sup (IsSemisimpleModule.range (LinearMap.inl A M N))
      (IsSemisimpleModule.range (LinearMap.inr A M N))
    rw [LinearMap.sup_range_inl_inr] at hsup
    exact IsSemisimpleModule.congr Submodule.topEquiv.symm
  have h1 : ∀ (φ : Module.End A (M × N)) (n : N), (φ (0, n)).1 = 0 := fun φ n =>
    LinearMap.congr_fun (hNM ((LinearMap.fst A M N).comp (φ.comp (LinearMap.inr A M N)))) n
  have h2 : ∀ (φ : Module.End A (M × N)) (m : M), (φ (m, 0)).2 = 0 := fun φ m =>
    LinearMap.congr_fun (hMN ((LinearMap.snd A M N).comp (φ.comp (LinearMap.inl A M N)))) m
  -- The projection onto `M` commutes with every `A`-endomorphism of `M × N`.
  let p : Module.End (Module.End A (M × N)) (M × N) :=
    { toFun := fun x => (x.1, 0)
      map_add' := fun x y => by simp
      map_smul' := fun φ x => by
        change ((φ x).1, (0 : N)) = φ (x.1, 0)
        have hx : x = (x.1, 0) + (0, x.2) := by simp
        refine Prod.ext ?_ (h2 φ x.1).symm
        conv_lhs => rw [hx]
        rw [map_add, Prod.fst_add, h1, add_zero] }
  let bM := Module.finBasis ℂ M
  let bN := Module.finBasis ℂ N
  classical
  obtain ⟨r, hr⟩ := jacobson_density p
    ((Finset.univ.image fun i => ((bM i, 0) : M × N)) ∪
      (Finset.univ.image fun j => ((0, bN j) : M × N)))
  have hrM : DistribSMul.toLinearMap ℂ M r = LinearMap.id := by
    refine bM.ext fun i => ?_
    have hi := hr (bM i, 0) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
    have := congrArg Prod.fst hi
    simpa [p] using this.symm
  have hrN : DistribSMul.toLinearMap ℂ N r = 0 := by
    refine bN.ext fun j => ?_
    have hj := hr (0, bN j) (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ j)))
    have := congrArg Prod.snd hj
    simpa [p] using this.symm
  have htr := h r
  rw [hrM, hrN, LinearMap.trace_id, map_zero, mul_zero] at htr
  exact (Module.finrank_pos (R := ℂ) (M := M)).ne'
    (by exact_mod_cast (mul_eq_zero.mp htr).resolve_left hb)

end Algebra

section Separation

universe uG uV uW

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- An irreducible admissible representation has a nonzero distribution character: on the
unit of the Hecke corner of a compact open subgroup with nonzero fixed vectors it is the
dimension of the fixed vectors. -/
theorem exists_distribution_ne_zero {ρ : Representation ℂ G V} (hρ : IsAdmissible ρ)
    (hρirr : ρ.IsIrreducible) :
    ∃ f : SchwartzBruhat G, Character.distribution μ ρ hρ f ≠ 0 := by
  have := nontrivial_of_isIrreducible hρirr
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨K, hK, hvK, -⟩ := exists_compactOpen_fixed hρ.1 hρ.1 v v
  let _ := Hecke.cornerModule μ ρ hρ.1 K hK
  have := Hecke.cornerModule_isScalarTower μ ρ hρ.1 K hK
  have := hρ.2 K
  have hne : Nontrivial (fixedVectors ρ K.toSubgroup) :=
    ⟨⟨⟨v, hvK⟩, 0, fun h => hv (congrArg Subtype.val h)⟩⟩
  refine ⟨Hecke.HeckeAlgebra.toTestFunction μ
    (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK 1), ?_⟩
  rw [distribution_corner]
  have hid : Hecke.cornerAction μ ρ hρ.1 K hK 1 = LinearMap.id := by
    change DistribSMul.toLinearMap ℂ (fixedVectors ρ K.toSubgroup)
      (1 : Hecke.HeckeAlgebra.Corner μ K hK) = LinearMap.id
    ext x
    simp
  rw [hid, LinearMap.trace_id]
  exact_mod_cast (Module.finrank_pos (R := ℂ) (M := fixedVectors ρ K.toSubgroup)).ne'

/-- Irreducible admissible representations whose distribution characters satisfy
`b · Θ_ρ = a · Θ_σ` with `a ≠ 0` are equivalent. -/
theorem nonempty_equiv_of_distribution_proportional {ρ : Representation ℂ G V}
    {σ : Representation ℂ G W} (hρ : IsAdmissible ρ) (hσ : IsAdmissible σ)
    (hρirr : ρ.IsIrreducible) (hσirr : σ.IsIrreducible) {a b : ℂ} (ha : a ≠ 0)
    (hdist : ∀ f, b * Character.distribution μ ρ hρ f = a * Character.distribution μ σ hσ f) :
    Nonempty (ρ.Equiv σ) := by
  have := nontrivial_of_isIrreducible hρirr
  have := nontrivial_of_isIrreducible hσirr
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  obtain ⟨K, hK, hvK, hwK⟩ := exists_compactOpen_fixed hρ.1 hσ.1 v w
  let _ := Hecke.cornerModule μ ρ hρ.1 K hK
  let _ := Hecke.cornerModule μ σ hσ.1 K hK
  have := Hecke.cornerModule_isScalarTower μ ρ hρ.1 K hK
  have := Hecke.cornerModule_isScalarTower μ σ hσ.1 K hK
  have := hρ.2 K
  have := hσ.2 K
  have hneρ : fixedVectors ρ K.toSubgroup ≠ ⊥ := fun h =>
    hv ((Submodule.mem_bot ℂ).mp (h ▸ hvK))
  have hneσ : fixedVectors σ K.toSubgroup ≠ ⊥ := fun h =>
    hw ((Submodule.mem_bot ℂ).mp (h ▸ hwK))
  have := CompactCoefficientClass.isSimpleModule_fixedVectors μ ρ hρ.1 K hK hρirr hneρ
  have := CompactCoefficientClass.isSimpleModule_fixedVectors μ σ hσ.1 K hK hσirr hneσ
  obtain ⟨φ⟩ := nonempty_linearEquiv_of_trace_proportional
    (A := Hecke.HeckeAlgebra.Corner μ K hK)
    (M := fixedVectors ρ K.toSubgroup) (N := fixedVectors σ K.toSubgroup) ha fun r => by
      have hr := hdist (Hecke.HeckeAlgebra.toTestFunction μ
        (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK r))
      simp only [distribution_corner] at hr
      exact hr
  let a : fixedVectors ρ K.toSubgroup := ⟨v, hvK⟩
  have ha' : (a : V) ≠ 0 := hv
  have hb : ((φ a : fixedVectors σ K.toSubgroup) : W) ≠ 0 := by
    intro h
    apply ha'
    have h0 : φ a = 0 := Subtype.ext h
    simpa using congrArg Subtype.val (φ.map_eq_zero_iff.mp h0)
  refine Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff μ K hK hρ.1 hρirr hσ.1 hσirr
    a (φ a) ha' hb fun e => ?_
  have hφ : φ (Hecke.cornerAction μ ρ hρ.1 K hK e a) =
      Hecke.cornerAction μ σ hσ.1 K hK e (φ a) := φ.map_smul e a
  rw [← hφ, φ.map_eq_zero_iff]

end Separation

end CharacterSeparation

end Langlands
