import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.CyclicFactors
import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitClosed

/-! # Ordered norms, a Hilbert 90 cochain and `d`-th roots near one

Algebraic and topological tools for the closedness of twisted orbits under a cyclic action of
order `d`. For an automorphism `σ` of a group, the ordered norm of a product `t z` is the
ordered norm of `t` for the twisted automorphism `Ad(z) ∘ σ`, times the ordered norm of `z`. In
a commutative group with `σ^d = 1`, an element `u` of norm one gives the cochain
`s = ∏_{k<d} σ^k(u)^k` with `s⁻¹ σ(s) = u^d`. The `d`-th power map of the unit group of a
characteristic-zero nonarchimedean local field, of a finite reduced algebra over it, of the
commutant of a regular semisimple unit, and of a finite product of local fields, is open and has
finitely many roots of one. -/

noncomputable section

set_option autoImplicit false

open Filter Matrix Topology
open Langlands.Shimura Langlands.TraceFormula Langlands.HarmonicAnalysis.Distribution
open Langlands.GaloisCohomology.Local

namespace Langlands.BaseChange.Unitary

universe u v r

/-! ### Ordered norms -/

section OrderedNorm

variable {A : Type*} [Group A]

theorem orderedNorm_one (σ : MulAut A) (d : ℕ) : orderedNorm σ d 1 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih => rw [orderedNorm_succ, ih, map_one, one_mul]

/-- The ordered norm unfolded from the left. -/
theorem orderedNorm_succ' (σ : MulAut A) (d : ℕ) (x : A) :
    orderedNorm σ (d + 1) x = x * σ (orderedNorm σ d x) := by
  induction d with
  | zero =>
    rw [orderedNorm_succ, orderedNorm_zero, map_one, pow_zero, MulAut.one_apply, one_mul,
      mul_one]
  | succ d ih =>
    calc orderedNorm σ (d + 1 + 1) x = orderedNorm σ (d + 1) x * (σ ^ (d + 1)) x :=
          orderedNorm_succ σ (d + 1) x
      _ = x * σ (orderedNorm σ d x) * σ ((σ ^ d) x) := by rw [ih, pow_succ', MulAut.mul_apply]
      _ = x * σ (orderedNorm σ (d + 1) x) := by rw [orderedNorm_succ σ d x, map_mul, mul_assoc]

/-- Powers of a twisted automorphism `Ad(z) ∘ σ`. -/
theorem conj_mul_pow (σ : MulAut A) (z : A) (k : ℕ) :
    (MulAut.conj z * σ) ^ k = MulAut.conj (orderedNorm σ k z) * σ ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, orderedNorm_zero, map_one, mul_one]
  | succ k ih =>
    rw [pow_succ', ih, orderedNorm_succ', pow_succ']
    ext a
    change z * σ (orderedNorm σ k z * (σ ^ k) a * (orderedNorm σ k z)⁻¹) * z⁻¹ =
      z * σ (orderedNorm σ k z) * σ ((σ ^ k) a) * (z * σ (orderedNorm σ k z))⁻¹
    rw [map_mul, map_mul, map_inv]
    group

/-- The ordered norm of a product `t z` splits off the ordered norm of `z`. -/
theorem orderedNorm_mul (σ : MulAut A) (k : ℕ) (t z : A) :
    orderedNorm σ k (t * z) = orderedNorm (MulAut.conj z * σ) k t * orderedNorm σ k z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orderedNorm_succ, orderedNorm_succ (MulAut.conj z * σ), orderedNorm_succ σ k z, ih,
      conj_mul_pow, MulAut.mul_apply, MulAut.conj_apply, map_mul]
    group

variable [TopologicalSpace A] [IsTopologicalGroup A]

omit [IsTopologicalGroup A] in
theorem continuous_mulAut_pow (σ : MulAut A) (hσ : Continuous σ) (k : ℕ) :
    Continuous (σ ^ k) := by
  induction k with
  | zero => exact continuous_id
  | succ k ih =>
    rw [pow_succ']
    exact hσ.comp ih

theorem continuous_orderedNorm (σ : MulAut A) (hσ : Continuous σ) (d : ℕ) :
    Continuous (orderedNorm σ d) :=
  continuous_list_prod (List.range d) fun k _ => continuous_mulAut_pow σ hσ k

end OrderedNorm

/-! ### A Hilbert 90 cochain -/

section Hilbert

variable {A : Type*} [CommGroup A]

theorem orderedNorm_pow (σ : MulAut A) (d m : ℕ) (x : A) :
    orderedNorm σ d (x ^ m) = orderedNorm σ d x ^ m := by
  simp only [orderedNorm_eq_prod, map_pow, Finset.prod_pow]

/-- The cochain `∏_{k<d} σ^k(u)^k`. -/
def hilbertCochain (σ : MulAut A) (d : ℕ) (u : A) : A :=
  ∏ k ∈ Finset.range d, ((σ ^ k) u) ^ k

/-- If `σ^d` fixes `u` and the ordered norm of `u` is one, the cochain `s` satisfies
`s⁻¹ σ(s) = u^d`. -/
theorem inv_mul_apply_hilbertCochain (σ : MulAut A) (d : ℕ) (u : A) (hper : (σ ^ d) u = u)
    (hN : orderedNorm σ d u = 1) :
    (hilbertCochain σ d u)⁻¹ * σ (hilbertCochain σ d u) = u ^ d := by
  have hσs : σ (hilbertCochain σ d u) = ∏ k ∈ Finset.range d, ((σ ^ (k + 1)) u) ^ k := by
    simp only [hilbertCochain, map_prod, map_pow, pow_succ' σ, MulAut.mul_apply]
  have h1 : (∏ k ∈ Finset.range d, ((σ ^ (k + 1)) u) ^ k) *
      ∏ k ∈ Finset.range d, (σ ^ (k + 1)) u = hilbertCochain σ d u * ((σ ^ d) u) ^ d := by
    rw [← Finset.prod_mul_distrib]
    have h := Finset.prod_range_succ' (fun k => ((σ ^ k) u) ^ k) d
    rw [Finset.prod_range_succ] at h
    simp only [pow_zero, mul_one] at h
    rw [hilbertCochain, h]
    exact Finset.prod_congr rfl fun k _ => (pow_succ _ k).symm
  have h2 : ∏ k ∈ Finset.range d, (σ ^ (k + 1)) u = 1 := by
    have h := Finset.prod_range_succ' (fun k => (σ ^ k) u) d
    rw [Finset.prod_range_succ] at h
    simp only [← orderedNorm_eq_prod, hN, hper, pow_zero, MulAut.one_apply, one_mul] at h
    exact mul_right_cancel (h.symm.trans (one_mul u).symm)
  rw [h2, mul_one, hper] at h1
  rw [hσs, h1, inv_mul_cancel_left]

end Hilbert

/-! ### Twisted norms of a fixed period -/

section TwistedNorm

variable {H : Type*} [Group H]

/-- If `θ^d = 1`, the twisted automorphism `Ad(Z) ∘ θ` fixes the ordered norm of `Z`. -/
theorem conj_mul_apply_orderedNorm (θ : MulAut H) {d : ℕ} (hθ : θ ^ d = 1) (Z : H) :
    (MulAut.conj Z * θ) (orderedNorm θ d Z) = orderedNorm θ d Z := by
  rw [MulAut.mul_apply, apply_orderedNorm, hθ, MulAut.one_apply, MulAut.conj_apply]
  group

/-- If `θ^d = 1`, then `(Ad(Z) ∘ θ)^d = Ad(N(Z))`. -/
theorem conj_mul_pow_of_period (θ : MulAut H) {d : ℕ} (hθ : θ ^ d = 1) (Z : H) :
    (MulAut.conj Z * θ) ^ d = MulAut.conj (orderedNorm θ d Z) := by
  rw [conj_mul_pow, hθ, mul_one]

/-- If `T Z` and `Z` have the same ordered norm, then `T` has ordered norm one for
`Ad(Z) ∘ θ`. -/
theorem orderedNorm_conj_mul_eq_one (θ : MulAut H) (d : ℕ) {T Z : H}
    (h : orderedNorm θ d (T * Z) = orderedNorm θ d Z) :
    orderedNorm (MulAut.conj Z * θ) d T = 1 := by
  rw [orderedNorm_mul] at h
  exact mul_right_cancel (h.trans (one_mul _).symm)

/-- If `θ^d = 1` and `T Z` and `Z` have the same ordered norm, then `T` commutes with the
ordered norm of `Z`. -/
theorem commute_orderedNorm_of_mul_eq (θ : MulAut H) {d : ℕ} (hθ : θ ^ d = 1) {T Z : H}
    (h : orderedNorm θ d (T * Z) = orderedNorm θ d Z) : Commute T (orderedNorm θ d Z) := by
  have hN := orderedNorm_conj_mul_eq_one θ d h
  have h' := apply_orderedNorm (MulAut.conj Z * θ) d T
  rw [hN, map_one, mul_one, conj_mul_pow_of_period θ hθ Z, MulAut.conj_apply] at h'
  have h'' := (inv_mul_eq_one.mp h'.symm).symm
  exact (mul_inv_eq_iff_eq_mul.mp h'').symm

end TwistedNorm

/-! ### `d`-th roots near one -/

/-- The `d`-th power map has finitely many roots of one and is an open map. -/
def PowRootData (d : ℕ) (A : Type*) [CommGroup A] [TopologicalSpace A] : Prop :=
  Finite {a : A // a ^ d = 1} ∧ IsOpenMap (fun a : A => a ^ d)

namespace PowRootData

variable {d : ℕ}

theorem of_equiv {A B : Type*} [CommGroup A] [CommGroup B] [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ* B) (hB : PowRootData d B) : PowRootData d A := by
  let := hB.1
  refine ⟨?_, ?_⟩
  · refine Finite.of_injective (fun a : {a : A // a ^ d = 1} =>
      (⟨e a.val, by rw [← map_pow, a.property, map_one]⟩ : {b : B // b ^ d = 1})) ?_
    exact fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  · have heq : (fun a : A => a ^ d) = e.symm ∘ (fun b : B => b ^ d) ∘ e := by
      funext a
      simp
    rw [heq]
    exact e.symm.toHomeomorph.isOpenMap.comp (hB.2.comp e.toHomeomorph.isOpenMap)

theorem pi {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, CommGroup (A i)]
    [∀ i, TopologicalSpace (A i)] (h : ∀ i, PowRootData d (A i)) :
    PowRootData d (∀ i, A i) := by
  classical
  let _ (i : ι) := (h i).1
  refine ⟨?_, ?_⟩
  · let code (a : {a : (∀ i, A i) // a ^ d = 1}) : ∀ i, {x : A i // x ^ d = 1} :=
      fun i => ⟨a.val i, congrFun a.property i⟩
    refine Finite.of_injective code fun a b hab => Subtype.ext (funext fun i => ?_)
    exact congrArg Subtype.val (congrFun hab i)
  · exact IsOpenMap.piMap (f := fun i (a : A i) => a ^ d) (fun i => (h i).2)
      (by simp [Filter.cofinite_eq_bot])

/-- Near one, a root of one is one. -/
theorem eventually_eq_one {A : Type*} [CommGroup A] [TopologicalSpace A] [T1Space A]
    (h : PowRootData d A) : ∀ᶠ a : A in 𝓝 1, a ^ d = 1 → a = 1 := by
  let E : Set A := {a | a ^ d = 1}
  let : Finite E := h.1
  have hE : IsClosed (E \ {1}) := (Set.toFinite E).sdiff.isClosed
  filter_upwards [hE.isOpen_compl.mem_nhds fun h1 => h1.2 rfl] with a ha hd
  by_contra hne
  exact ha ⟨hd, hne⟩

/-- The `d`-th powers of a neighborhood of one form a neighborhood of one. -/
theorem image_mem_nhds {A : Type*} [CommGroup A] [TopologicalSpace A] (h : PowRootData d A)
    {U : Set A} (hU : U ∈ 𝓝 (1 : A)) : (fun a : A => a ^ d) '' U ∈ 𝓝 (1 : A) := by
  simpa only [one_pow] using h.2.image_mem_nhds hU

end PowRootData

/-- **Roots of norm-one elements near one.** Let `A` and `B` be commutative topological
groups with `d`-th roots near one, `ρ` a continuous automorphism of `A`, `c : A → A`
continuous with `c 1 = 1` commuting with `d`-th powers, and `j : B →* A` continuous. For
`(τ, μ)` near `(1, 1)` with `N_ρ(τ) = 1` and `c(τ) = j(μ)`, there are `u` with `u^d = τ`,
`N_ρ(u) = 1`, and `l` with `c(u) = j(l)`. -/
theorem eventually_exists_root_of_orderedNorm_eq_one {A B : Type*} [CommGroup A]
    [TopologicalSpace A] [IsTopologicalGroup A] [T1Space A] [CommGroup B] [TopologicalSpace B]
    {d : ℕ} (hA : PowRootData d A) (hB : PowRootData d B) (ρ : MulAut A) (hρ : Continuous ρ)
    (c : A → A) (hc : Continuous c) (hc1 : c 1 = 1) (hcpow : ∀ x, c (x ^ d) = c x ^ d)
    (j : B →* A) (hj : Continuous j) :
    ∀ᶠ p in 𝓝 ((1 : A), (1 : B)), orderedNorm ρ d p.1 = 1 → c p.1 = j p.2 →
      ∃ u : A, ∃ l : B, u ^ d = p.1 ∧ orderedNorm ρ d u = 1 ∧ c u = j l := by
  have hW := hA.eventually_eq_one
  have hU₁ : ∀ᶠ x in 𝓝 (1 : A), orderedNorm ρ d x ^ d = 1 → orderedNorm ρ d x = 1 := by
    have ht := (continuous_orderedNorm ρ hρ d).tendsto (1 : A)
    rw [orderedNorm_one] at ht
    exact ht.eventually hW
  let f (p : A × B) : A := c p.1 * (j p.2)⁻¹
  have hf : Continuous f := (hc.comp continuous_fst).mul (hj.comp continuous_snd).inv
  have hU₂ : ∀ᶠ p in 𝓝 ((1 : A), (1 : B)), f p ^ d = 1 → f p = 1 := by
    have ht := hf.tendsto ((1 : A), (1 : B))
    have h1 : f ((1 : A), (1 : B)) = 1 := by
      change c 1 * (j 1)⁻¹ = 1
      rw [hc1, map_one, inv_one, mul_one]
    rw [h1] at ht
    exact ht.eventually hW
  rw [nhds_prod_eq] at hU₂
  obtain ⟨pa, hpa, pb, hpb, hpp⟩ := Filter.eventually_prod_iff.mp hU₂
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (hA.image_mem_nhds (hU₁.and hpa)) (hB.image_mem_nhds hpb)]
    with p hp hN hcτ
  obtain ⟨⟨u, ⟨hu₁, hu₂⟩, hu⟩, ⟨l, hl, hlμ⟩⟩ := hp
  replace hu : u ^ d = p.1 := hu
  replace hlμ : l ^ d = p.2 := hlμ
  refine ⟨u, l, hu, hu₁ (by rw [← orderedNorm_pow, hu, hN]), ?_⟩
  have he : f (u, l) ^ d = 1 := by
    change (c u * (j l)⁻¹) ^ d = 1
    rw [mul_pow, ← hcpow, inv_pow, ← map_pow, hu, hlμ, hcτ, mul_inv_cancel]
  exact mul_inv_eq_one.mp (hpp hu₂ hl he)


theorem powRootData_field {d : ℕ} (hd : d ≠ 0) (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K] :
    PowRootData d Kˣ := by
  let : NontriviallyNormedField K := LocalGalois.localNormedField K
  have hdK : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr hd
  refine ⟨?_, ?_⟩
  · let : NeZero d := ⟨hd⟩
    exact Finite.of_injective (fun a : {a : Kˣ // a ^ d = 1} =>
      (⟨a.val, (mem_rootsOfUnity d a.val).mpr a.property⟩ : rootsOfUnity d K))
      fun a b h => Subtype.ext (congrArg Subtype.val h)
  · let p : Kˣ →* Kˣ := powMonoidHom d
    let f : Kˣ →* p.range := p.codRestrict p.range fun x => ⟨x, rfl⟩
    have hopen : IsOpen (p.range : Set Kˣ) := isOpen_range_powMonoidHom hdK
    let : LocallyCompactSpace p.range := hopen.locallyCompactSpace
    let : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    let : SigmaCompactSpace Kᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
    let : SigmaCompactSpace Kˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
    have hsurj : Function.Surjective f :=
      fun y => y.property.imp fun _ hy => Subtype.ext hy
    have hcont : Continuous f := (continuous_pow d).subtype_mk _
    exact hopen.isOpenEmbedding_subtypeVal.isOpenMap.comp
      (f.isOpenMap_of_sigmaCompact hsurj hcont)

theorem powRootData_finiteAlgebra {d : ℕ} (hd : d ≠ 0)
    (F A : Type*) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [CommRing A] [Algebra F A] [Module.Finite F A] [IsReduced A]
    [TopologicalSpace A] [IsModuleTopology F A] : PowRootData d Aˣ := by
  let : IsArtinianRing A := IsArtinianRing.of_finite F A
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let K (I : MaximalSpectrum A) := A ⧸ I.asIdeal
  let _ (I : MaximalSpectrum A) : Field (K I) := Ideal.Quotient.field I.asIdeal
  let _ (I : MaximalSpectrum A) : CharZero (K I) :=
    charZero_of_injective_algebraMap (algebraMap F (K I)).injective
  let _ (I : MaximalSpectrum A) : Module.Finite F (K I) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom F A (K I)).toLinearMap
      Ideal.Quotient.mk_surjective
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let _ (I : MaximalSpectrum A) : NontriviallyNormedField (K I) :=
    LocalField.FiniteExtension.normedField F (K I)
  let _ (I : MaximalSpectrum A) : TopologicalSpace (K I) :=
    (LocalField.FiniteExtension.normedField F (K I)).toUniformSpace.toTopologicalSpace
  let _ (I : MaximalSpectrum A) : NormedAlgebra F (K I) :=
    LocalField.FiniteExtension.normedAlgebra F (K I)
  let _ (I : MaximalSpectrum A) : IsModuleTopology F (K I) :=
    isModuleTopologyOfFiniteDimensional
  let e : A ≃ₐ[F] (∀ I, K I) := (IsArtinianRing.equivPi A).restrictScalars F
  let eTop : A ≃ₜ* (∀ I, K I) :=
    { e.toRingEquiv.toMulEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearEquiv.toLinearMap
      continuous_invFun :=
        IsModuleTopology.continuous_of_linearMap e.symm.toLinearEquiv.toLinearMap }
  apply PowRootData.of_equiv
    ((Units.mapContinuousMulEquiv eTop).trans ContinuousMulEquiv.piUnits)
  apply PowRootData.pi
  intro I
  let : ValuativeRel (K I) := LocalField.FiniteExtension.valuativeRel F (K I)
  let : IsNonarchimedeanLocalField (K I) := LocalField.FiniteExtension.isLocalField F (K I)
  exact powRootData_field hd (K I)

/-- `d`-th roots near one in the units of a finite product of local fields. -/
theorem UnramifiedEtaleCoordinates.powRootData_units {F : Type r} [Field F] [CharZero F]
    [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    (E : UnramifiedEtaleCoordinates F) {d : ℕ} (hd : d ≠ 0) : PowRootData d E.Lˣ := by
  apply PowRootData.of_equiv ContinuousMulEquiv.piUnits
  apply PowRootData.pi
  intro i
  let : CharZero (E.B i) := charZero_of_injective_algebraMap (algebraMap F (E.B i)).injective
  exact powRootData_field hd (E.B i)

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n)

private abbrev RootCommutantAlgebra (g : D.H) (w : D.W) := AdjoinRoot (g.val w).charpoly

private instance (g : D.H) (w : D.W) : Module.Finite (D.B w) (RootCommutantAlgebra D g w) :=
  (g.val w).charpoly_monic.finite_adjoinRoot

private instance (g : D.H) (w : D.W) : TopologicalSpace (RootCommutantAlgebra D g w) :=
  moduleTopology (D.B w) (RootCommutantAlgebra D g w)

private instance (g : D.H) (w : D.W) :
    IsModuleTopology (D.B w) (RootCommutantAlgebra D g w) :=
  ⟨rfl⟩

private instance (g : D.H) (w : D.W) : IsTopologicalRing (RootCommutantAlgebra D g w) :=
  IsModuleTopology.isTopologicalRing (D.B w) (RootCommutantAlgebra D g w)

private theorem rootCommutantAlgebra_isReduced {g : D.H} (hg : D.IsRegularSemisimple g)
    (w : D.W) : IsReduced (RootCommutantAlgebra D g w) := by
  let := (regularMatrixCentralizerAlgebra (D.B w) n (g.val w) (hg w)).1
  exact Algebra.FormallyUnramified.isReduced_of_field (D.B w) _

/-- `d`-th roots near one in the commutant of a regular semisimple unit. -/
theorem unitCommutant_powRootData {d : ℕ} (hd : d ≠ 0) {g : D.H}
    (hg : D.IsRegularSemisimple g) :
    let := D.unitCommutantCommGroup hg
    PowRootData d (D.unitCommutant g) := by
  classical
  let A := RootCommutantAlgebra D g
  let M (w : D.W) := Matrix (Fin n) (Fin n) (D.B w)
  let eval (w : D.W) : A w →ₐ[D.B w] M w := charpolyRootEvaluation (g.val w)
  have eval_inj (w : D.W) : Function.Injective (eval w) :=
    (regularMatrixCentralizerAlgebra (D.B w) n (g.val w) (hg w)).2.2.1
  have eval_range (w : D.W) (a : M w) : a ∈ Set.range (eval w) ↔ Commute a (g.val w) :=
    (regularMatrixCentralizerAlgebra (D.B w) n (g.val w) (hg w)).2.2.2 a
  let _ (w : D.W) : T2Space (A w) := (finiteAlgebraTopology (D.B w) (A w)).1
  have eval_emb (w : D.W) : IsClosedEmbedding (eval w) := by
    let : NontriviallyNormedField (D.B w) := LocalGalois.localNormedField (D.B w)
    let : CompleteSpace (D.B w) := LocalGalois.localNormedField_complete (D.B w)
    exact LinearMap.isClosedEmbedding_of_injective (f := (eval w).toLinearMap)
      (LinearMap.ker_eq_bot.mpr (eval_inj w))
  let f (w : D.W) : (A w)ˣ →* (M w)ˣ := Units.map (eval w).toMonoidHom
  let φ : (∀ w, (A w)ˣ) →* D.H := ContinuousMulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun w => (f w).comp (Pi.evalMonoidHom (fun w => (A w)ˣ) w))
  have hφ (x : ∀ w, (A w)ˣ) : φ x ∈ D.unitCommutant g := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Commute.units_of_val
    funext w
    exact ((eval_range w _).mp ⟨(x w).val, rfl⟩).eq
  let fC := φ.codRestrict (D.unitCommutant g) hφ
  have hfC : Topology.IsEmbedding fC := Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    (ContinuousMulEquiv.piUnits.symm.toHomeomorph.isEmbedding.comp
      (Topology.IsEmbedding.piMap fun w => (eval_emb w).units_map.isEmbedding))
  have hsurj : Function.Surjective fC := by
    intro c
    have preimage (t : D.unitCommutant g) (w : D.W) :
        ∃ a : A w, eval w a = t.val.val w :=
      (eval_range w _).mpr
        (congrFun (D.mem_unitCommutant_iff.mp t.property).units_val.eq w)
    choose a ha using preimage c
    choose b hb using preimage c⁻¹
    have hab (w : D.W) : a w * b w = 1 := eval_inj w (by
      rw [map_mul, map_one, ha, hb]
      exact congrFun c.val.val_inv w)
    have hba (w : D.W) : b w * a w = 1 := eval_inj w (by
      rw [map_mul, map_one, ha, hb]
      exact congrFun c.val.inv_val w)
    exact ⟨fun w => ⟨a w, b w, hab w, hba w⟩, Subtype.ext (Units.ext (funext ha))⟩
  let e := MulEquiv.ofBijective fC ⟨hfC.injective, hsurj⟩
  let eTop : (∀ w, (A w)ˣ) ≃ₜ* D.unitCommutant g :=
    { e with
      continuous_toFun := hfC.continuous
      continuous_invFun :=
        (e.toEquiv.toHomeomorphOfIsInducing hfC.isInducing).continuous_invFun }
  let := D.unitCommutantCommGroup hg
  apply PowRootData.of_equiv eTop.symm
  apply PowRootData.pi
  intro w
  let := rootCommutantAlgebra_isReduced D hg w
  exact powRootData_finiteAlgebra hd (D.B w) (A w)

end UnramifiedUnitaryDatum

end Langlands.BaseChange.Unitary
