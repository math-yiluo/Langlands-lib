import Langlands.Endoscopy.Weighted.FacetTameSplitPoint
import Langlands.Endoscopy.Weighted.TameSplitting
import Langlands.Endoscopy.Weighted.PinnedRadicalProof
import Langlands.Geometry.Building.TameDescent.RadicalExtension
import Langlands.Geometry.Building.TorusFiltration.TameGalois

/-! # Proof of `FacetTameSplitFieldStatement`

A chart realizing a transport is defined over a Kummer field `E_n = F(μ_n, ϖ_n)` of the
tame frame, and the ramification index of `E_n` divides `n`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Henniart.Laumon
open Langlands.Geometry.Building (IsRamificationIndex IsValuationExtension)
open scoped GeometricLie ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

section Ramification

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}

/-- The residue characteristic of `F` is the characteristic of the frame's residue field. -/
private theorem ringChar_residue_eq_frame (A : FieldFrame k F) :
    ringChar 𝓀[F] = ringChar k := by
  have : CharP 𝓀[F] (ringChar k) :=
    charP_of_injective_ringHom A.residue.symm.toRingHom.injective (ringChar k)
  exact ringChar.eq 𝓀[F] (ringChar k)

/-- An integer prime to the residue characteristic has norm one. -/
private theorem norm_natCast_eq_one {N : ℕ} (hN : ¬ ringChar 𝓀[F] ∣ N) :
    letI := LocalGalois.localNormedField F
    ‖(N : F)‖ = 1 := by
  let := LocalGalois.localNormedField F
  have hunit : IsUnit (N : 𝒪[F]) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    rw [map_natCast]
    intro h0
    exact hN ((CharP.cast_eq_zero_iff 𝓀[F] (ringChar 𝓀[F]) N).mp h0)
  have hval : ValuativeRel.valuation F (N : F) = 1 := by
    have h := (Valuation.integer.integers (ValuativeRel.valuation F)).isUnit_iff_valuation_eq_one.mp
      hunit
    simpa using h
  apply le_antisymm
  · rw [← norm_one (α := F), LocalGalois.localNormedField_le, hval, map_one]
  · rw [← norm_one (α := F), LocalGalois.localNormedField_le, hval, map_one]

section Inertia

attribute [local instance] Langlands.Geometry.Building.baseNormedField
  Langlands.Geometry.Building.basePerfectResidueLocalField

/-- An element of the inertia group (the lower ramification group of index `0`) of the
Kummer field `E_n` fixes the `n`-th roots of unity: it lies in `kummerInertia n`. -/
theorem kummer_lowerRamificationGroup_zero_le_inertia (B : TameFrame A)
    (N : TameIndex (ringChar k)) :
    FontaineWintenberger.lowerRamificationGroup (B.kummerField N ≃ₐ[F] B.kummerField N)
      (IsLocalRing.maximalIdeal (FontaineWintenberger.spectralIntegerRing F (B.kummerField N))) 0 ≤
      B.kummerInertia N := by
  intro g hg ζ hζ
  rw [FontaineWintenberger.mem_lowerRamificationGroup_iff] at hg
  have h1N : 1 ≤ N.val := N.prop.1
  have hN0 : N.val ≠ 0 := N.prop.1.ne'
  have hζO : ζ ∈ FontaineWintenberger.spectralIntegerRing F (B.kummerField N) := by
    have h1 : FontaineWintenberger.spectralValuation F (B.kummerField N) ζ ^ N.val = 1 := by
      rw [← map_pow, hζ, map_one]
    exact (pow_le_one_iff_of_nonneg zero_le hN0).mp h1.le
  let z : FontaineWintenberger.spectralIntegerRing F (B.kummerField N) := ⟨ζ, hζO⟩
  have hz : z ^ N.val = 1 := Subtype.ext (by simpa [z] using hζ)
  have hmem : g • z - z ∈
      IsLocalRing.maximalIdeal (FontaineWintenberger.spectralIntegerRing F (B.kummerField N)) := by
    simpa using hg z
  have hp : ¬ ringChar 𝓀[F] ∣ N.val := by
    rw [ringChar_residue_eq_frame A]
    exact N.prop.2
  have hunit : IsUnit ((N.val : ℕ) :
      FontaineWintenberger.spectralIntegerRing F (B.kummerField N)) := by
    have hnorm := norm_natCast_eq_one (F := F) hp
    have hNl : ((N.val : ℕ) : B.kummerField N) ≠ 0 := by
      intro h
      have hF : (N.val : F) = 0 := by
        apply (algebraMap F (B.kummerField N)).injective
        rw [map_natCast, map_zero]
        exact h
      rw [hF, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hinv : ((N.val : ℕ) : B.kummerField N)⁻¹ ∈
        FontaineWintenberger.spectralIntegerRing F (B.kummerField N) := by
      rw [FontaineWintenberger.mem_spectralIntegerRing]
      have he : ((N.val : ℕ) : B.kummerField N)⁻¹ =
          algebraMap F (B.kummerField N) ((N.val : F)⁻¹) := by
        rw [map_inv₀, map_natCast]
      rw [he, spectralNorm_extends, norm_inv, hnorm, inv_one]
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    change ((N.val : ℕ) : B.kummerField N) * ((N.val : ℕ) : B.kummerField N)⁻¹ = 1
    exact mul_inv_cancel₀ hNl
  let y := g • z * z ^ (N.val - 1)
  have hy : y - 1 ∈
      IsLocalRing.maximalIdeal (FontaineWintenberger.spectralIntegerRing F (B.kummerField N)) := by
    have h : (g • z - z) * z ^ (N.val - 1) = y - 1 := by
      rw [sub_mul, ← pow_succ', Nat.sub_add_cancel h1N, hz]
    rw [← h]
    exact Ideal.mul_mem_right _ _ hmem
  have hyN : y ^ N.val = 1 ^ N.val := by
    simp only [y]
    rw [mul_pow, ← smul_pow', hz, smul_one, one_mul, ← pow_mul, mul_comm, pow_mul, hz, one_pow, one_pow]
  have hy1 : y = 1 :=
    Langlands.Geometry.Building.eq_of_pow_eq_of_sub_one_mem hunit hyN hy (by simp)
  have hgz : g • z = z := by
    calc g • z = y * z := by
          simp only [y]
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel h1N, hz, mul_one]
      _ = z := by rw [hy1, one_mul]
  exact congrArg Subtype.val hgz

/-- The ramification index of the Kummer field `E_n`, for any local-field structure on it
extending that of `F`, divides `n`. -/
theorem kummer_exists_ramificationIndex_dvd (B : TameFrame A)
    (N : TameIndex (ringChar k)) [ValuativeRel (B.kummerField N)]
    [TopologicalSpace (B.kummerField N)] [IsNonarchimedeanLocalField (B.kummerField N)]
    [ValuativeExtension F (B.kummerField N)] :
    ∃ e : ℕ, IsRamificationIndex F (B.kummerField N) e ∧ e ∣ N.val := by
  have he := Langlands.Geometry.Building.isRamificationIndex_integerRing F (B.kummerField N)
  refine ⟨_, he, ?_⟩
  rw [← Langlands.Geometry.Building.tameDescentIntermediateField_degree F (B.kummerField N) he]
  have hle : IntermediateField.fixedField (B.kummerInertia N) ≤
      Langlands.Geometry.Building.tameDescentIntermediateField F (B.kummerField N) :=
    IntermediateField.fixedField_le (kummer_lowerRamificationGroup_zero_le_inertia B N)
  calc Module.finrank (Langlands.Geometry.Building.tameDescentIntermediateField F
        (B.kummerField N)) (B.kummerField N)
      ∣ Module.finrank (IntermediateField.fixedField (B.kummerInertia N)) (B.kummerField N) :=
        IntermediateField.finrank_dvd_of_le_left hle
    _ = Nat.card (B.kummerInertia N) := IntermediateField.finrank_fixedField_eq_card _
    _ = N.val := B.card_kummerInertia N

end Inertia

end Ramification

section Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {t : Transport R k}

local notation "K" => SeparableClosure F

/-- The tame operator acting trivially on residues and on the chosen roots. -/
private def trivialOp : TameOperator k := ⟨1, 1⟩

private theorem trivialOp_realizes (B : TameFrame A) :
    (trivialOp : TameOperator k).Realizes B 1 := by
  refine ⟨fun x => ⟨x, rfl, rfl⟩, fun e => ⟨1, ?_, ?_⟩⟩
  · simp
  · simp [trivialOp, Langlands.Henniart.Laumon.TameRoots.component]

private theorem trivialOp_realizedBy {σ : Gal(K/F)}
    (hσ : ∀ z : B.tameField, σ z.val = z.val) :
    (trivialOp : TameOperator k).RealizedBy B σ :=
  ⟨1, trivialOp_realizes B, fun z => hσ z⟩

/-- A Galois element fixing the tame field acts on the toral coordinates of a chart
realizing a transport through their values. -/
private theorem smul_expand_toral {C : Chart R P} (h : C.Realizes t) {σ : Gal(K/F)}
    (hσ : ∀ z : B.tameField, σ z.val = z.val) (X : ToralPoint D K) :
    σ • C.expand (X, 0) = C.expand ((galoisValues σ).comp X, 0) := by
  have h1 := h.tangent trivialOp 1 (trivialOp_realizedBy (fun _ => rfl)) X
  have h2 := h.tangent trivialOp σ (trivialOp_realizedBy hσ) X
  rw [one_smul] at h1
  have hw : weylPoint (t.weight trivialOp) X = X :=
    (congrArg Prod.fst (C.expand.injective h1)).symm
  rw [h2, changePoint, hw]

/-- Every geometric tangent vector is fixed by the fixing subgroup of a finite intermediate
field. -/
private theorem exists_finite_fixing_vector (C : Chart R P) (w : Additive (lieKernel C.G K)) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧ ∀ σ ∈ E.fixingSubgroup, σ • w = w := by
  obtain ⟨E, hE, hfix⟩ := PinnedRadicalProof.exists_finite_fixing_dualNumber F K
    (Langlands.GroupScheme.GaloisPoint.coordinates F C.G (DualNumber K) w.toMul.val)
  exact ⟨E, hE, fun σ hσ => PinnedRadicalProof.smul_eq_of_coordinates F K C.G w σ (hfix σ hσ)⟩

/-- The coordinate functionals of a basis of the character lattice, with values in the
image of `ℤ`. -/
private def basisPoint {ι : Type*} (b : Module.Basis ι ℤ D.X) (j : ι) : ToralPoint D K :=
  (Algebra.linearMap ℤ K).comp (b.coord j)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem basisPoint_apply_basis {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℤ D.X)
    (i j : ι) : basisPoint (F := F) b j (b i) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [basisPoint]
  · simp [basisPoint, h]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A toral point is the combination of the coordinate functionals with its values on the
basis. -/
private theorem toral_decomp {ι : Type*} [Fintype ι] (b : Module.Basis ι ℤ D.X)
    (X : ToralPoint D K) : X = ∑ j, X (b j) • basisPoint (F := F) b j := by
  classical
  refine b.ext fun i => ?_
  rw [LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, basisPoint_apply_basis, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_ite_eq]
  simp

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem galoisValues_comp_basisPoint {ι : Type*} (σ : Gal(K/F))
    (b : Module.Basis ι ℤ D.X) (j : ι) :
    (galoisValues σ).comp (basisPoint (F := F) b j) = basisPoint b j :=
  LinearMap.ext fun χ => by
    simp [galoisValues, basisPoint]

private theorem expand_sum (C : Chart R P) {ι : Type*} [Fintype ι] (c : ι → K)
    (Y : ι → ToralPoint D K) :
    C.expand (∑ j, c j • Y j, 0) = ∑ j, c j • C.expand (Y j, 0) := by
  have h : ((∑ j, c j • Y j, (0 : R → K)) : ToralPoint D K × (R → K)) =
      ∑ j, c j • (Y j, (0 : R → K)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [h, map_sum]
  simp only [map_smul]

private theorem smul_sum_smul (C : Chart R P) {ι : Type*} [Fintype ι] (σ : Gal(K/F))
    (c : ι → K) (w : ι → Additive (lieKernel C.G K)) :
    σ • ∑ j, c j • w j = ∑ j, σ (c j) • σ • w j := by
  change lieKernelMapLinear C.G σ.toAlgHom _ =
    ∑ j, σ (c j) • lieKernelMapLinear C.G σ.toAlgHom (w j)
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smulₛₗ]
  rfl

/-- A Galois element fixing the images of the coordinate functionals acts on all toral
coordinates through their values. -/
private theorem tangent_of_fixes (C : Chart R P) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℤ D.X) {σ : Gal(K/F)}
    (hσ : ∀ j, σ • C.expand (basisPoint b j, 0) = C.expand (basisPoint b j, 0))
    (X : ToralPoint D K) :
    σ • C.expand (X, 0) = C.expand ((galoisValues σ).comp X, 0) := by
  calc σ • C.expand (X, 0) = σ • C.expand (∑ j, X (b j) • basisPoint b j, 0) := by
        rw [← toral_decomp b X]
    _ = ∑ j, σ (X (b j)) • σ • C.expand (basisPoint b j, 0) := by
        rw [expand_sum, smul_sum_smul]
    _ = ∑ j, ((galoisValues σ).comp X) (b j) • C.expand (basisPoint b j, 0) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hσ j]
        rfl
    _ = C.expand (∑ j, ((galoisValues σ).comp X) (b j) • basisPoint b j, 0) :=
        (expand_sum C _ _).symm
    _ = C.expand ((galoisValues σ).comp X, 0) := by
        rw [← toral_decomp b]

/-- A chart realizing a transport is defined over a Kummer field `E_n`. -/
theorem Chart.exists_kummerField_rationalOver {C : Chart R P} (h : C.Realizes t) :
    ∃ n : TameIndex (ringChar k), ∀ σ ∈ (B.kummerField n).fixingSubgroup,
      (∀ X : ToralPoint D K, σ • C.expand (X, 0) = C.expand ((galoisValues σ).comp X, 0)) ∧
      ∀ a : R, σ • C.root a = C.root a := by
  classical
  have hpr : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  let ι := Module.Free.ChooseBasisIndex ℤ D.X
  let b : Module.Basis ι ℤ D.X := Module.Free.chooseBasis ℤ D.X
  let v : R ⊕ ι → Additive (lieKernel C.G K) :=
    Sum.elim C.root (fun j => C.expand (basisPoint b j, 0))
  let H : Subgroup Gal(K/F) := ⨅ s, MulAction.stabilizer Gal(K/F) (v s)
  have hmemH : ∀ σ, σ ∈ H ↔ ∀ s, σ • v s = v s := fun σ => by
    simp only [H, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  choose E hE hfix using fun s => exists_finite_fixing_vector C (v s)
  let E' : IntermediateField F K := ⨆ s, E s
  have hE' : FiniteDimensional F E' := IntermediateField.finiteDimensional_iSup_of_finite
  have hle : E'.fixingSubgroup ≤ H := fun σ hσ => (hmemH σ).mpr fun s =>
    hfix s σ (IntermediateField.fixingSubgroup_le (le_iSup E s) hσ)
  have hopen : IsOpen (H : Set Gal(K/F)) :=
    Subgroup.isOpen_mono hle (IntermediateField.fixingSubgroup_isOpen E')
  have hTH : ∀ σ : Gal(K/F), (∀ z : B.tameField, σ z.val = z.val) → σ ∈ H := by
    intro σ hσ
    refine (hmemH σ).mpr ?_
    rintro (a | j)
    · exact h.tame σ hσ a
    · change σ • C.expand (basisPoint b j, 0) = C.expand (basisPoint b j, 0)
      rw [smul_expand_toral h hσ, galoisValues_comp_basisPoint]
  have hcpt : IsCompact (H : Set Gal(K/F))ᶜ := hopen.isClosed_compl.isCompact
  have : Nonempty (TameIndex (ringChar k)) := ⟨TameIndex.one hpr⟩
  obtain ⟨n, hn⟩ := hcpt.elim_directed_family_closed
    (fun n : TameIndex (ringChar k) => ((B.kummerField n).fixingSubgroup : Set Gal(K/F)))
    (fun n => IntermediateField.fixingSubgroup_isClosed (B.kummerField n))
    (by
      refine Set.disjoint_left.mpr fun g hgH hg => hgH ?_
      have hg' : ∀ n, g ∈ (B.kummerField n).fixingSubgroup := Set.mem_iInter.mp hg
      exact hTH g (B.fixes_tameField hg'))
    (fun a c => ⟨TameIndex.mul hpr a c,
      IntermediateField.fixingSubgroup_le (B.kummerField_mono (dvd_mul_right a.val c.val)),
      IntermediateField.fixingSubgroup_le (B.kummerField_mono (dvd_mul_left c.val a.val))⟩)
  refine ⟨n, fun σ hσ => ?_⟩
  have hσH : σ ∈ H := by
    by_contra hσH
    exact Set.disjoint_left.mp hn hσH hσ
  have hfixσ := (hmemH σ).mp hσH
  exact ⟨tangent_of_fixes C b (fun j => hfixσ (Sum.inr j)), fun a => hfixσ (Sum.inl a)⟩

end Chart

/-- **Proof of `FacetTameSplitFieldStatement`.** The splitting field is a Kummer field
`E_n = F(μ_n, ϖ_n)` of the tame frame, with its spectral local-field structure. -/
theorem facetTameSplitField : FacetTameSplitFieldStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t hreal
  obtain ⟨n, hn⟩ := C.exists_kummerField_rationalOver hreal
  let := LocalField.FiniteExtension.normedField F (B.kummerField n)
  let iV : ValuativeRel (B.kummerField n) :=
    LocalField.FiniteExtension.valuativeRel F (B.kummerField n)
  have iL : IsNonarchimedeanLocalField (B.kummerField n) :=
    LocalField.FiniteExtension.isLocalField F (B.kummerField n)
  have : ValuativeExtension F (B.kummerField n) :=
    Langlands.GaloisCohomology.Local.spectral_valuativeExtension F (B.kummerField n)
  obtain ⟨e, he, hen⟩ := kummer_exists_ramificationIndex_dvd B n
  refine ⟨B.kummerField n, inferInstance, iV, inferInstance, iL, inferInstance, inferInstance,
    inferInstance, e, (B.kummerField n).val,
    LocalField.FiniteExtension.algebraMap_vle_iff F (B.kummerField n), he, ?_, ?_⟩
  · rw [ringChar_residue_eq_frame A]
    exact fun hdvd => n.prop.2 (hdvd.trans hen)
  · have hfix : ∀ σ : Gal(SeparableClosure F/F),
        (∀ z : B.kummerField n, σ ((B.kummerField n).val z) = (B.kummerField n).val z) →
        σ ∈ (B.kummerField n).fixingSubgroup := fun σ hσ =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun z hz => hσ ⟨z, hz⟩
    exact ⟨fun σ hσ X => (hn σ (hfix σ hσ)).1 X, fun σ hσ a => (hn σ (hfix σ hσ)).2 a⟩

end Langlands.Endoscopy.Weighted.Facet
