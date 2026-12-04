import Langlands.BaseChange.TwistedCharacter.LinearIndependence

/-!
# Test values of twisted characters for character twists

Let `G` be a locally profinite group, `χ : G → ℂ` a function with nonzero values, and `ρ i`
finitely many pairwise inequivalent irreducible admissible representations of `G` with nonzero
endomorphisms `T i` satisfying `ρ i g ∘ T i = χ g · (T i ∘ ρ i g)`. For `G = GL_n(F)` and
`χ = κ ∘ det` these are the `κ`-intertwiners (isomorphisms of `κπ` onto `π`) of Henniart–Lemaire
(2010), 2.6–2.7. Every family of values of the twisted distributions `φ ↦ tr(ρ i(φ) ∘ T i)` is
attained by one test function, and these distributions are linearly independent.

The proof is the Hecke-corner argument of the module
`Langlands.BaseChange.TwistedCharacter.LinearIndependence`, whose twisting hypothesis is used
there only to show that `T i` preserves the fixed vectors of small compact open subgroups. Here
`T i` is injective because its kernel is a subrepresentation. For a vector `v` with `T i v ≠ 0`,
`χ` is trivial on the intersection of the stabilizers of `v` and of `T i v` (an element fixing
both satisfies `T i v = χ k · T i v`), so `T i` preserves the fixed vectors of every compact open
subgroup of that intersection. Smoothness provides such subgroups.
-/

noncomputable section

namespace Langlands

open MeasureTheory HarmonicAnalysis

universe uI uG uV

namespace BaseChange

section Corner

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Fixed-corner interpolation of twisted characters for endomorphisms that preserve the fixed
vectors of a compact open subgroup `K`. If every representation in a finite family of pairwise
inequivalent irreducible admissible representations has a nonzero `K`-fixed vector and the
injective endomorphisms `T i` preserve the `K`-fixed vectors, every family of values of the
twisted distributions is attained by one element of the Hecke corner of `K`. -/
theorem exists_twistedDistribution_corner_values_of_preserves
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    {ι : Type uI} [Fintype ι] {V : ι → Type uV} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    (hρ : ∀ i, IsAdmissible (ρ i)) (hirr : ∀ i, (ρ i).IsIrreducible)
    (hne : Pairwise fun i j => ¬ Nonempty ((ρ i).Equiv (ρ j)))
    (hfix : ∀ i, fixedVectors (ρ i) K.toSubgroup ≠ ⊥)
    (T : ∀ i, Module.End ℂ (V i))
    (hTK : ∀ i, ∀ w ∈ fixedVectors (ρ i) K.toSubgroup,
      T i w ∈ fixedVectors (ρ i) K.toSubgroup)
    (hTinj : ∀ i, Function.Injective (T i)) (c : ι → ℂ) :
    ∃ e : Hecke.HeckeAlgebra.Corner μ K hK, ∀ i,
      twistedDistribution μ (ρ i) (hρ i) (T i)
        (Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK e)) =
      c i := by
  classical
  have hvex : ∀ i, ∃ v : V i, v ∈ fixedVectors (ρ i) K.toSubgroup ∧ v ≠ 0 := fun i => by
    have := Submodule.nontrivial_iff_ne_bot.mpr (hfix i)
    obtain ⟨v, hv⟩ := exists_ne (0 : fixedVectors (ρ i) K.toSubgroup)
    exact ⟨v, v.property, fun h => hv (Subtype.ext h)⟩
  choose v hvK hv using hvex
  let M : ι → Type uV := fun i => fixedVectors (ρ i) K.toSubgroup
  let : ∀ i, Module (Hecke.HeckeAlgebra.Corner μ K hK) (M i) :=
    fun i => Hecke.cornerModule μ (ρ i) (hρ i).1 K hK
  have : ∀ i, IsScalarTower ℂ (Hecke.HeckeAlgebra.Corner μ K hK) (M i) :=
    fun i => Hecke.cornerModule_isScalarTower μ (ρ i) (hρ i).1 K hK
  have : ∀ i, FiniteDimensional ℂ (M i) := fun i => (hρ i).2 K
  have : ∀ i, IsSimpleModule (Hecke.HeckeAlgebra.Corner μ K hK) (M i) := by
    intro i
    apply CompactCoefficientClass.isSimpleModule_fixedVectors μ
      (ρ i) (hρ i).1 K hK (hirr i)
    intro h
    exact hv i ((Submodule.mem_bot ℂ).mp (h ▸ hvK i))
  have hcorner : Pairwise (fun i j =>
      ¬ Nonempty (M i ≃ₗ[Hecke.HeckeAlgebra.Corner μ K hK] M j)) := by
    intro i j hij ⟨φ⟩
    apply hne hij
    let a : M i := ⟨v i, hvK i⟩
    have hb : ((φ a : M j) : V j) ≠ 0 := by
      intro h
      have h0 : φ a = 0 := Subtype.ext h
      exact hv i (congrArg Subtype.val (φ.map_eq_zero_iff.mp h0))
    refine Hecke.nonempty_equiv_of_cornerAction_eq_zero_iff μ K hK
      (hρ i).1 (hirr i) (hρ j).1 (hirr j) a (φ a) (hv i) hb
      fun e => ?_
    have hφ : φ (Hecke.cornerAction μ (ρ i) (hρ i).1 K hK e a) =
        Hecke.cornerAction μ (ρ j) (hρ j).1 K hK e (φ a) :=
      φ.map_smul e a
    rw [← hφ, φ.map_eq_zero_iff]
  let B : ∀ i, Module.End ℂ (M i) := fun i => (T i).restrict (hTK i)
  have hBinj : ∀ i, Function.Injective (B i) := fun i x y hxy =>
    Subtype.ext (hTinj i (congrArg Subtype.val hxy))
  let C := Hecke.HeckeAlgebra.Corner μ K hK
  let toTest : C →ₗ[ℂ] SchwartzBruhat G :=
    (Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup).subtype.comp
      (Hecke.HeckeAlgebra.Corner.toBiInvariant μ K hK).toLinearMap
  let D (i : ι) : C →ₗ[ℂ] ℂ := (twistedDistribution μ (ρ i) (hρ i) (T i)).comp toTest
  change ∃ e, ∀ i, D i e = c i
  have hsep (j : ι) : ∃ e, ∀ i, D i e = if i = j then 1 else 0 := by
    obtain ⟨r, hr⟩ := FiniteSimpleTrace.exists_action_projection M hcorner j
    let Ej := LinearEquiv.ofInjectiveEndo (B j) (hBinj j)
    obtain ⟨s, hs⟩ := RankOneGraded.exists_forall_eq_smul_of_isSimpleModule
      (A := C) Ej.symm.toLinearMap
    let d : ℂ := Module.finrank ℂ (M j)
    refine ⟨d⁻¹ • (r * s), fun i => ?_⟩
    rw [map_smul, smul_eq_mul]
    change d⁻¹ * twistedDistribution μ (ρ i) (hρ i) (T i) (toTest (r * s)) = _
    rw [show toTest (r * s) =
        Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK (r * s))
        from rfl, twistedDistribution_corner_of_preserves_fixedVectors μ (ρ i) (hρ i)
          (T i) K hK (hTK i)]
    by_cases hij : i = j
    · subst i
      have hrj : Hecke.cornerAction μ (ρ j) (hρ j).1 K hK r = LinearMap.id := by
        have h := hr j
        simp only [↓reduceIte] at h
        exact h
      have hsj : Hecke.cornerAction μ (ρ j) (hρ j).1 K hK s = Ej.symm.toLinearMap :=
        LinearMap.ext fun x => (hs x).symm
      have hact : Hecke.cornerAction μ (ρ j) (hρ j).1 K hK (r * s) ∘ₗ (T j).restrict (hTK j) =
          LinearMap.id := by
        rw [map_mul, Module.End.mul_eq_comp, hrj, hsj, LinearMap.id_comp]
        ext x
        exact congrArg Subtype.val (Ej.symm_apply_apply x)
      have : Nontrivial (M j) := IsSimpleModule.nontrivial C (M j)
      have hd : d ≠ 0 := Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := M j)).ne'
      rw [hact, LinearMap.trace_id]
      simpa only [↓reduceIte] using inv_mul_cancel₀ hd
    · have hri : Hecke.cornerAction μ (ρ i) (hρ i).1 K hK r = 0 := by
        have h := hr i
        simp only [hij, ↓reduceIte] at h
        exact h
      rw [map_mul, Module.End.mul_eq_comp, hri, LinearMap.zero_comp, LinearMap.zero_comp,
        map_zero, mul_zero]
      simp [hij]
  choose e he using hsep
  refine ⟨∑ j, c j • e j, fun i => ?_⟩
  simp [map_sum, he, smul_eq_mul]

end Corner

section CharacterTwist

variable {G : Type uG} [Group G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A nonzero endomorphism `T` with `ρ g ∘ T = χ g · (T ∘ ρ g)` for nonzero scalars `χ g` is
injective when `ρ` is irreducible: its kernel is a subrepresentation. -/
theorem injective_of_character_twisted (ρ : Representation ℂ G V) (hirr : ρ.IsIrreducible)
    (χ : G → ℂ) (hχ : ∀ g, χ g ≠ 0) (T : Module.End ℂ V) (hT0 : T ≠ 0)
    (hT : ∀ g, ρ g ∘ₗ T = χ g • (T ∘ₗ ρ g)) : Function.Injective T := by
  let S : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker T
      apply_mem_toSubmodule := fun g v hv => by
        have h := LinearMap.congr_fun (hT g) v
        simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
        rw [LinearMap.mem_ker] at hv ⊢
        rw [hv, map_zero] at h
        exact (smul_eq_zero.mp h.symm).resolve_left (hχ g) }
  rcases hirr.eq_bot_or_eq_top S with h | h
  · rw [← LinearMap.ker_eq_bot]
    exact congrArg Subrepresentation.toSubmodule h
  · exfalso
    apply hT0
    ext v
    have hv : v ∈ S.toSubmodule := by rw [h]; exact Submodule.mem_top
    exact LinearMap.mem_ker.mp hv

/-- If `ρ g ∘ T = χ g · (T ∘ ρ g)` and `T v ≠ 0`, then `χ` is `1` on every element `k` that
fixes both `v` and `T v`. -/
theorem character_eq_one_of_fixes (ρ : Representation ℂ G V) (χ : G → ℂ)
    (T : Module.End ℂ V) (hT : ∀ g, ρ g ∘ₗ T = χ g • (T ∘ₗ ρ g)) {v : V} (hv : T v ≠ 0)
    {k : G} (hkv : ρ k v = v) (hkTv : ρ k (T v) = T v) : χ k = 1 := by
  have h := LinearMap.congr_fun (hT k) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, hkv, hkTv] at h
  have h' : (χ k - 1) • T v = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hv)

/-- If `ρ g ∘ T = χ g · (T ∘ ρ g)` and `χ` is `1` on a subgroup `H`, then `T` preserves the
`H`-fixed vectors. -/
theorem mem_fixedVectors_of_character_twisted (ρ : Representation ℂ G V) (χ : G → ℂ)
    (T : Module.End ℂ V) (hT : ∀ g, ρ g ∘ₗ T = χ g • (T ∘ₗ ρ g)) (H : Subgroup G)
    (hH : ∀ k ∈ H, χ k = 1) {w : V} (hw : w ∈ fixedVectors ρ H) :
    T w ∈ fixedVectors ρ H := by
  intro k
  change ρ k (T w) = T w
  have h := LinearMap.congr_fun (hT k) w
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h
  rw [h, hH k k.property, one_smul]
  exact congrArg T (hw k)

end CharacterTwist

section TestValues

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Interpolation of character-twisted characters. Let `ρ i` be finitely many pairwise
inequivalent irreducible admissible representations of `G`, `χ : G → ℂ` a function with
nonzero values and `T i` nonzero endomorphisms with `ρ i g ∘ T i = χ g · (T i ∘ ρ i g)`. Every
family of values of the twisted distributions `φ ↦ tr(ρ i(φ) ∘ T i)` is attained by one test
function. -/
theorem exists_twistedDistribution_test_values_of_character
    {ι : Type uI} [Fintype ι] {V : ι → Type uV} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    (hρ : ∀ i, IsAdmissible (ρ i)) (hirr : ∀ i, (ρ i).IsIrreducible)
    (hne : Pairwise fun i j => ¬ Nonempty ((ρ i).Equiv (ρ j)))
    (χ : G → ℂ) (hχ : ∀ g, χ g ≠ 0) (T : ∀ i, Module.End ℂ (V i)) (hT0 : ∀ i, T i ≠ 0)
    (hT : ∀ i g, ρ i g ∘ₗ T i = χ g • (T i ∘ₗ ρ i g)) (c : ι → ℂ) :
    ∃ f : SchwartzBruhat G, ∀ i, twistedDistribution μ (ρ i) (hρ i) (T i) f = c i := by
  classical
  have hvex : ∀ i, ∃ v : V i, T i v ≠ 0 := fun i => by
    by_contra h
    push Not at h
    exact hT0 i (LinearMap.ext h)
  choose v hv using hvex
  choose U hU using fun i => (hρ i).1 (v i)
  choose U' hU' using fun i => (hρ i).1 (T i (v i))
  obtain ⟨K, hKU, hK, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅
    (Finset.univ.inf U ⊓ Finset.univ.inf U')
  have hKi (i : ι) : K ≤ U i ⊓ U' i := le_inf
    (hKU.trans (inf_le_left.trans (Finset.inf_le (Finset.mem_univ i))))
    (hKU.trans (inf_le_right.trans (Finset.inf_le (Finset.mem_univ i))))
  have hχK (i : ι) : ∀ k ∈ K.toSubgroup, χ k = 1 := fun k hk =>
    character_eq_one_of_fixes (ρ i) χ (T i) (hT i) (hv i)
      (hU i ⟨k, ((hKi i) hk).1⟩) (hU' i ⟨k, ((hKi i) hk).2⟩)
  have hfix i : fixedVectors (ρ i) K.toSubgroup ≠ ⊥ := by
    have hvK : v i ∈ fixedVectors (ρ i) K.toSubgroup := fun k => hU i ⟨k, ((hKi i) k.property).1⟩
    intro h
    have hv0 : v i = 0 := (Submodule.mem_bot ℂ).mp (h ▸ hvK)
    exact hv i (by rw [hv0, map_zero])
  obtain ⟨e, he⟩ := exists_twistedDistribution_corner_values_of_preserves μ K hK ρ hρ hirr hne
    hfix T (fun i w hw => mem_fixedVectors_of_character_twisted (ρ i) χ (T i) (hT i)
      K.toSubgroup (hχK i) hw)
    (fun i => injective_of_character_twisted (ρ i) (hirr i) χ hχ (T i) (hT0 i) (hT i)) c
  exact ⟨Hecke.HeckeAlgebra.toTestFunction μ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra μ K hK e), he⟩

/-- Linear independence of character-twisted characters: for pairwise inequivalent irreducible
admissible representations `ρ i` and nonzero endomorphisms `T i` with
`ρ i g ∘ T i = χ g · (T i ∘ ρ i g)`, `χ` with nonzero values, the twisted distributions are
linearly independent over `ℂ`. -/
theorem twistedDistribution_linearIndependent_of_character
    {ι : Type uI} [Fintype ι] {V : ι → Type uV} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (ρ : ∀ i, Representation ℂ G (V i))
    (hρ : ∀ i, IsAdmissible (ρ i)) (hirr : ∀ i, (ρ i).IsIrreducible)
    (hne : Pairwise fun i j => ¬ Nonempty ((ρ i).Equiv (ρ j)))
    (χ : G → ℂ) (hχ : ∀ g, χ g ≠ 0) (T : ∀ i, Module.End ℂ (V i)) (hT0 : ∀ i, T i ≠ 0)
    (hT : ∀ i g, ρ i g ∘ₗ T i = χ g • (T i ∘ₗ ρ i g)) :
    LinearIndependent ℂ fun i => twistedDistribution μ (ρ i) (hρ i) (T i) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  obtain ⟨f, hf⟩ := exists_twistedDistribution_test_values_of_character μ ρ hρ hirr hne χ hχ
    T hT0 hT (fun i => if i = j then 1 else 0)
  have h := LinearMap.congr_fun hc f
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hf] using h

end TestValues

end BaseChange

end Langlands
