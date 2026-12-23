import Langlands.Endoscopy.Rigid.LevelArchimedean
import Langlands.GaloisCohomology.Local.FiniteLevelCoboundary
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof
import Langlands.GroupScheme.Torus.SplitCoverCocycleVanishing
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.GroupScheme.Rational.AnisotropicGaloisFixedCharacters
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # `H²(Γ, T(K)) = 0` for an anisotropic torus over a local field -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Endoscopy.Rigid.AnisotropicTorusH2

open GroupScheme GroupScheme.TorusPointsTensorGalois

section Fixed

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- Every finite-dimensional subextension of `K/F` is contained in a finite Galois one, read on
fixing subgroups. -/
theorem exists_finiteGalois_le (E : IntermediateField F K) [FiniteDimensional F E] :
    ∃ L : FiniteGaloisIntermediateField F K,
      L.toIntermediateField.fixingSubgroup ≤ E.fixingSubgroup := by
  have h : (E.fixingSubgroup : Set (K ≃ₐ[F] K)) ∈ nhds 1 :=
    E.fixingSubgroup_isOpen.mem_nhds (one_mem _)
  rw [InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois] at h
  obtain ⟨L, hL⟩ := h
  exact ⟨L, hL⟩

/-- The Galois actions on the character and cocharacter lattices of `T_K` are trivial on the
fixing subgroup of a finite Galois subextension. -/
theorem exists_finiteGalois_lattice_trivial (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hTK : IsSplitTorus (baseChanged F K T).toGrp) :
    ∃ L : FiniteGaloisIntermediateField F K, ∀ n ∈ L.toIntermediateField.fixingSubgroup,
      characterLattice.galoisRepresentation F K T n = 1 ∧
        cocharacterLattice.galoisRepresentation F K T n = 1 := by
  obtain ⟨E, hE, hEtriv⟩ := torusLatticeGaloisContinuity F K T hTK
  obtain ⟨L, hL⟩ := exists_finiteGalois_le F K E
  exact ⟨L, fun n hn => hEtriv n fun x hx =>
    (IntermediateField.mem_fixingSubgroup_iff E n).1 (hL hn) x hx⟩

/-- **No invariant cocharacters.** For an anisotropic torus `T` over `F`, the only cocharacter of
`T_K` fixed by `Gal(K/F)` is `0`. -/
theorem cocharacter_eq_zero_of_fixed (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (hTa : IsAnisotropic T.toGrp)
    (ν : cocharacterLattice (baseChanged F K T))
    (hν : ∀ σ : K ≃ₐ[F] K, cocharacterLattice.galoisRepresentation F K T σ ν = ν) : ν = 0 := by
  classical
  have hTK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) T hT
  have : IsAffineHom T.toGrp.X.hom :=
    (IsTorus.isConnectedReductive_of_fieldSplitting hT).isAffineHom
  have : Smooth T.toGrp.X.hom := hT.smooth
  have hid : IsClosedSubgroup (𝟙 T.toGrp) := by
    change IsClosedImmersion (𝟙 T.toGrp.X.left)
    infer_instance
  obtain ⟨L, hL⟩ := exists_finiteGalois_lattice_trivial F K T hTK
  let N := L.toIntermediateField.fixingSubgroup
  have : N.Normal := inferInstance
  let ρ := characterLattice.galoisRepresentation F K T
  have hNker : N ≤ ρ.ker := fun n hn => (hL n hn).1
  let ρQ : Representation ℤ ((K ≃ₐ[F] K) ⧸ N) _ := QuotientGroup.lift N ρ hNker
  have hρQ : ∀ σ : K ≃ₐ[F] K, ρQ (σ : (K ≃ₐ[F] K) ⧸ N) = ρ σ := fun σ =>
    QuotientGroup.lift_mk _ _ σ
  have : Finite ((K ≃ₐ[F] K) ⧸ N) :=
    Subgroup.quotient_finite_of_isOpen N L.toIntermediateField.fixingSubgroup_isOpen
  let := Fintype.ofFinite ((K ≃ₐ[F] K) ⧸ N)
  have hpair : ∀ χ, latticePairing (baseChanged F K T) χ ν = 0 := by
    intro χ
    have hfix : ∀ σ : K ≃ₐ[F] K, ρ σ (CocharacterAveraging.orbitSum ρQ χ) =
        CocharacterAveraging.orbitSum ρQ χ := by
      intro σ
      rw [← hρQ]
      exact CocharacterAveraging.orbitSum_fixed ρQ χ _
    have h0 := IsAnisotropic.galoisFixed_character_eq_zero hTa hid hT K _ hfix
    have hterm : ∀ q, latticePairing (baseChanged F K T) (ρQ q χ) ν =
        latticePairing (baseChanged F K T) χ ν := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H σ =>
        rw [hρQ]
        have h := latticePairing_galoisRepresentation F K T σ χ ν
        rwa [hν σ] at h
    have hsum : latticePairing (baseChanged F K T) (CocharacterAveraging.orbitSum ρQ χ) ν =
        Fintype.card ((K ≃ₐ[F] K) ⧸ N) • latticePairing (baseChanged F K T) χ ν := by
      rw [CocharacterAveraging.orbitSum, map_sum, LinearMap.sum_apply]
      simp only [hterm, Finset.sum_const, Finset.card_univ]
    rw [h0, map_zero, LinearMap.zero_apply] at hsum
    exact (smul_eq_zero.mp hsum.symm).resolve_left Fintype.card_ne_zero
  apply hTK.isPerfPair_latticePairing.bijective_right.injective
  apply LinearMap.ext
  intro χ
  rw [LinearMap.flip_apply, LinearMap.flip_apply, hpair, map_zero]

end Fixed

section Continuity

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

set_option maxHeartbeats 900000 in
/-- The Galois orbit map of a `K`-point of a connected reductive group is locally constant. -/
theorem isLocallyConstant_smul {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (g : affinePoints G (CommAlgCat.of F K)) :
    IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • g := by
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F K
    (fun _ : PUnit.{u+1} => GaloisPoint.coordinates F G K g)
  have hnear : {τ : K ≃ₐ[F] K | τ • g = g} ∈ 𝓝 1 := by
    refine (krullTopology_mem_nhds_one_iff F K _).mpr ⟨E, hE, fun τ hτ => ?_⟩
    change GaloisPoint.conjugate F K G τ g = g
    apply (GaloisPoint.coordinates F G K).injective
    ext a
    rw [GaloisPoint.coordinates_conjugate]
    exact DFunLike.congr_fun (hfix τ hτ PUnit.unit) a
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have hcont : Continuous (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) := continuous_const.mul continuous_id
  have ht : Filter.Tendsto (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    simpa only [inv_mul_cancel] using hcont.tendsto σ
  have he : ∀ᶠ τ in 𝓝 σ, (σ⁻¹ * τ) • g = g := ht hnear
  refine he.mono fun τ hτ => ?_
  simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (σ • ·) hτ

/-- A locally constant function on `Γ × Γ` is invariant under right translation, in each
variable, by the fixing subgroup of a finite Galois subextension. -/
theorem exists_finiteGalois_rightInvariant₂ {Y : Type*}
    {c : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → Y} (hc : IsLocallyConstant c) :
    ∃ L : FiniteGaloisIntermediateField F K, ∀ σ τ, ∀ n ∈ L.toIntermediateField.fixingSubgroup,
      c (σ * n, τ) = c (σ, τ) ∧ c (σ, τ * n) = c (σ, τ) := by
  have hloc : ∀ p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K), ∃ L : FiniteGaloisIntermediateField F K,
      ∀ m ∈ L.toIntermediateField.fixingSubgroup, ∀ m' ∈ L.toIntermediateField.fixingSubgroup,
        c (p.1 * m, p.2 * m') = c p := by
    intro p
    have ho : IsOpen {q : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) | c (p.1 * q.1, p.2 * q.2) = c p} :=
      (hc.comp_continuous ((continuous_const.mul continuous_fst).prodMk
        (continuous_const.mul continuous_snd))).isOpen_fiber (c p)
    have hmem : ((1 : K ≃ₐ[F] K), (1 : K ≃ₐ[F] K)) ∈
        {q : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) | c (p.1 * q.1, p.2 * q.2) = c p} := by
      simp
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 (ho.mem_nhds hmem)
    rw [InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois] at hu hv
    obtain ⟨L₁, hL₁⟩ := hu
    obtain ⟨L₂, hL₂⟩ := hv
    refine ⟨L₁ ⊔ L₂, fun m hm m' hm' => huv (a := (m, m')) ⟨hL₁ ?_, hL₂ ?_⟩⟩
    · exact IntermediateField.fixingSubgroup_le
        (show L₁.toIntermediateField ≤ (L₁ ⊔ L₂).toIntermediateField from le_sup_left) hm
    · exact IntermediateField.fixingSubgroup_le
        (show L₂.toIntermediateField ≤ (L₁ ⊔ L₂).toIntermediateField from le_sup_right) hm'
  choose L hL using hloc
  let U : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → Set ((K ≃ₐ[F] K) × (K ≃ₐ[F] K)) := fun p =>
    (fun q => (p.1⁻¹ * q.1, p.2⁻¹ * q.2)) ⁻¹'
      ((L p).toIntermediateField.fixingSubgroup ×ˢ (L p).toIntermediateField.fixingSubgroup)
  have hUo : ∀ p, IsOpen (U p) := fun p =>
    (((L p).toIntermediateField.fixingSubgroup_isOpen).prod
      ((L p).toIntermediateField.fixingSubgroup_isOpen)).preimage
      ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun p _ => Set.mem_iUnion.2 ⟨p, by
      show (p.1⁻¹ * p.1, p.2⁻¹ * p.2) ∈
        ((L p).toIntermediateField.fixingSubgroup : Set (K ≃ₐ[F] K)) ×ˢ
          ((L p).toIntermediateField.fixingSubgroup : Set (K ≃ₐ[F] K))
      rw [inv_mul_cancel, inv_mul_cancel]
      exact ⟨one_mem _, one_mem _⟩⟩)
  refine ⟨t.sup L, fun σ τ n hn => ?_⟩
  obtain ⟨p, hp, hσ, hτ⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ (σ, τ)))
  have hle : (L p).toIntermediateField ≤ (t.sup L).toIntermediateField :=
    Finset.le_sup (f := L) hp
  have hn' : n ∈ (L p).toIntermediateField.fixingSubgroup :=
    IntermediateField.fixingSubgroup_le hle hn
  have hσ' : p.1⁻¹ * σ ∈ (L p).toIntermediateField.fixingSubgroup := hσ
  have hτ' : p.2⁻¹ * τ ∈ (L p).toIntermediateField.fixingSubgroup := hτ
  have h0 : c (σ, τ) = c p := by
    have := hL p _ hσ' _ hτ'
    rwa [mul_inv_cancel_left, mul_inv_cancel_left] at this
  constructor
  · have := hL p _ (mul_mem hσ' hn') _ hτ'
    rw [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_left] at this
    rw [this, h0]
  · have := hL p _ hσ' _ (mul_mem hτ' hn')
    rw [mul_inv_cancel_left, ← mul_assoc, mul_inv_cancel_left] at this
    rw [this, h0]

end Continuity

section Tensor

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

open Langlands.ClassFieldTheory.Local (unitsRepresentation)
open scoped MonoidalCategory

omit [IsSepClosure F K] in
/-- Tensor evaluation `Kˣ ⊗ X_*(T) ≃ T(K)` intertwines the Galois actions. -/
theorem coefficientPointEquiv_smul (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hTK : IsSplitTorus (baseChanged F K T).toGrp) (σ : K ≃ₐ[F] K)
    (x : (unitsRepresentation F K ⊗ Rep.of (latticeRepresentation F K T).ρ).V) :
    (coefficientPointEquiv F K T hTK
        ((unitsRepresentation F K ⊗ Rep.of (latticeRepresentation F K T).ρ).ρ σ x)).toMul =
      σ • (coefficientPointEquiv F K T hTK x).toMul :=
  congrArg (fun a : Additive (affinePoints T.toGrp (CommAlgCat.of F K)) => a.toMul)
    (Rep.hom_comm_apply (tensorPointIso F K T hTK).hom σ x)

/-- **Nonarchimedean case.** Over a nonarchimedean local field, every locally constant
`2`-cocycle of `Gal(K/F)` in the `K`-points of an anisotropic torus is a coboundary. -/
theorem isTwoCoboundary_of_nonarchimedean [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (hTa : IsAnisotropic T.toGrp)
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → affinePoints T.toGrp (CommAlgCat.of F K)}
    (hc : IsTwoCocycle c) : IsTwoCoboundary c := by
  classical
  have hTK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) T hT
  have := latticeRepresentation_free F K T hTK
  let ψ := (latticeRepresentation F K T).ρ
  let e : (unitsRepresentation F K ⊗ Rep.of ψ).V ≃ₗ[ULift.{u} ℤ]
      Additive (affinePoints T.toGrp (CommAlgCat.of F K)) := coefficientPointEquiv F K T hTK
  have he : ∀ σ (x : (unitsRepresentation F K ⊗ Rep.of ψ).V),
      (e ((unitsRepresentation F K ⊗ Rep.of ψ).ρ σ x)).toMul = σ • (e x).toMul :=
    coefficientPointEquiv_smul F K T hTK
  have hadd : ∀ x y : (unitsRepresentation F K ⊗ Rep.of ψ).V,
      (e (x + y)).toMul = (e x).toMul * (e y).toMul := fun x y =>
    congrArg Additive.toMul (e.map_add x y)
  have hsub : ∀ x y : (unitsRepresentation F K ⊗ Rep.of ψ).V,
      (e (x - y)).toMul = (e x).toMul / (e y).toMul := fun x y =>
    congrArg Additive.toMul (e.map_sub x y)
  have hinj : ∀ x y : (unitsRepresentation F K ⊗ Rep.of ψ).V, (e x).toMul = (e y).toMul → x = y :=
    fun x y h => e.injective (Additive.toMul.injective h)
  let c' : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) → (unitsRepresentation F K ⊗ Rep.of ψ).V :=
    fun p => e.symm (Additive.ofMul (c p.1 p.2))
  have hc' : ∀ σ τ, (e (c' (σ, τ))).toMul = c σ τ := fun σ τ => by
    simp only [c', LinearEquiv.apply_symm_apply, toMul_ofMul]
  obtain ⟨L₁, hL₁⟩ := exists_finiteGalois_lattice_trivial F K T hTK
  obtain ⟨L₂, hL₂⟩ := exists_finiteGalois_rightInvariant₂ F K hc.1
  let L₀ := L₁ ⊔ L₂
  have h₁ : ∀ n ∈ L₀.toIntermediateField.fixingSubgroup,
      n ∈ L₁.toIntermediateField.fixingSubgroup := fun n hn =>
    IntermediateField.fixingSubgroup_le
      (show L₁.toIntermediateField ≤ L₀.toIntermediateField from le_sup_left) hn
  have h₂ : ∀ n ∈ L₀.toIntermediateField.fixingSubgroup,
      n ∈ L₂.toIntermediateField.fixingSubgroup := fun n hn =>
    IntermediateField.fixingSubgroup_le
      (show L₂.toIntermediateField ≤ L₀.toIntermediateField from le_sup_right) hn
  have hψ : ∀ n ∈ L₀.toIntermediateField.fixingSubgroup, ψ n = 1 := fun n hn =>
    LinearMap.ext fun ν => LinearMap.congr_fun (hL₁ n (h₁ n hn)).2 ν
  have hell : ∀ x, (∀ σ, ψ σ x = x) → x = 0 := fun x hx =>
    cocharacter_eq_zero_of_fixed F K T hT hTa x hx
  have hcoc : ∀ σ τ υ, c' (σ * τ, υ) + c' (σ, τ) =
      (unitsRepresentation F K ⊗ Rep.of ψ).ρ σ (c' (τ, υ)) + c' (σ, τ * υ) := by
    intro σ τ υ
    apply hinj
    rw [hadd, hadd, he, hc', hc', hc', hc']
    exact (mul_comm _ _).trans (hc.2 σ τ υ).symm
  have hfin : ∀ σ τ, ∀ n ∈ L₀.toIntermediateField.fixingSubgroup,
      c' (σ * n, τ) = c' (σ, τ) ∧ c' (σ, τ * n) = c' (σ, τ) := by
    intro σ τ n hn
    obtain ⟨h1, h2⟩ := hL₂ σ τ n (h₂ n hn)
    exact ⟨congrArg (fun a => e.symm (Additive.ofMul a)) h1,
      congrArg (fun a => e.symm (Additive.ofMul a)) h2⟩
  obtain ⟨L, f, hf, hcf⟩ :=
    GaloisCohomology.Local.exists_coboundary_of_finiteLevel ψ L₀ hψ hell c' hcoc hfin
  refine ⟨fun σ => (e (f σ)).toMul,
    GaloisCohomology.Local.isLocallyConstant_of_rightInvariant F K _ L.toIntermediateField
      fun σ n hn => by simp only [hf σ n hn], fun σ τ => ?_⟩
  change c σ τ = σ • (e (f τ)).toMul * ((e (f (σ * τ))).toMul)⁻¹ * (e (f σ)).toMul
  rw [← hc' σ τ, hcf σ τ, hadd, hsub, he, div_eq_mul_inv]

open ArchimedeanGalois in
/-- Hilbert's theorem 90 for `K/F` with `F ≅ ℝ`: a unit `w` with `w · s(w) = 1` for complex
conjugation `s` is `v / s(v)`. -/
theorem exists_eq_div_conj (e₀ : F ≃+* ℝ) (w : Kˣ) (hw : w * conj (K := K) e₀ • w = 1) :
    ∃ v : Kˣ, w = v / conj (K := K) e₀ • v := by
  have hcoe : ∀ v : Kˣ, ((conj (K := K) e₀ • v : Kˣ) : K) = conj (K := K) e₀ (v : K) := fun _ => rfl
  have hss : ∀ x : K, conj (K := K) e₀ (conj (K := K) e₀ x) = x := fun x => by
    rw [← AlgEquiv.mul_apply, conj_mul_self, AlgEquiv.one_apply]
  have hw' : (w : K) * conj (K := K) e₀ (w : K) = 1 := by
    have h := congrArg Units.val hw
    rwa [Units.val_mul, hcoe, Units.val_one] at h
  by_cases h : (w : K) = -1
  · obtain ⟨x, hx⟩ : ∃ x : K, conj (K := K) e₀ x ≠ x := by
      by_contra! h'
      exact conj_ne_one e₀ (AlgEquiv.ext fun x => (h' x).trans (AlgEquiv.one_apply x).symm)
    have hv : x - conj (K := K) e₀ x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have hv' : conj (K := K) e₀ x - x ≠ 0 := sub_ne_zero.mpr hx
    refine ⟨Units.mk0 _ hv, Units.ext ?_⟩
    rw [Units.val_div_eq_div_val, hcoe, Units.val_mk0, h, map_sub, hss, eq_div_iff hv']
    ring
  · have hv : 1 + (w : K) ≠ 0 := fun h' => h (by linear_combination h')
    have hden : 1 + conj (K := K) e₀ (w : K) ≠ 0 := fun h0 =>
      hv ((conj (K := K) e₀).injective (by rw [map_add, map_one, map_zero, h0]))
    have hsw : conj (K := K) e₀ (w : K) = (w : K)⁻¹ := eq_inv_of_mul_eq_one_right hw'
    refine ⟨Units.mk0 _ hv, Units.ext ?_⟩
    rw [Units.val_div_eq_div_val, hcoe, Units.val_mk0, map_add, map_one, eq_div_iff hden, hsw,
      mul_add, mul_one, mul_inv_cancel₀ w.ne_zero, add_comm]

open ArchimedeanGalois in
/-- Over `F ≅ ℝ`, every `K`-point of an anisotropic torus fixed by complex conjugation `s` is a
norm `s(b) b`. -/
theorem exists_eq_conj_smul_mul (e₀ : F ≃+* ℝ) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (hTa : IsAnisotropic T.toGrp)
    (a : affinePoints T.toGrp (CommAlgCat.of F K)) (ha : conj (K := K) e₀ • a = a) :
    ∃ b, a = conj (K := K) e₀ • b * b := by
  classical
  have hTK := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) T hT
  have hs : conj (K := K) e₀ * conj e₀ = 1 := conj_mul_self e₀
  let ψ := (latticeRepresentation F K T).ρ
  have hfree : Module.Free (ULift.{u} ℤ) (Rep.of ψ).V := latticeRepresentation_free F K T hTK
  let e : (unitsRepresentation F K ⊗ Rep.of ψ).V ≃ₗ[ULift.{u} ℤ]
      Additive (affinePoints T.toGrp (CommAlgCat.of F K)) := coefficientPointEquiv F K T hTK
  have he : ∀ σ (x : (unitsRepresentation F K ⊗ Rep.of ψ).V),
      (e ((unitsRepresentation F K ⊗ Rep.of ψ).ρ σ x)).toMul = σ • (e x).toMul :=
    coefficientPointEquiv_smul F K T hTK
  have hadd : ∀ x y : (unitsRepresentation F K ⊗ Rep.of ψ).V,
      (e (x + y)).toMul = (e x).toMul * (e y).toMul := fun x y =>
    congrArg Additive.toMul (e.map_add x y)
  -- complex conjugation acts by `-1` on cocharacters
  have hψs : ∀ ν, ψ (conj e₀) ν = -ν := by
    intro ν
    have hfix : ∀ σ, ψ σ (ν + ψ (conj e₀) ν) = ν + ψ (conj e₀) ν := by
      intro σ
      rcases eq_one_or_eq_conj e₀ σ with rfl | rfl
      · rw [map_one, Module.End.one_apply]
      · rw [map_add, ← Module.End.mul_apply, ← map_mul, hs, map_one, Module.End.one_apply,
          add_comm]
    exact eq_neg_of_add_eq_zero_right (cocharacter_eq_zero_of_fixed F K T hT hTa _ hfix)
  let τ := (unitsRepresentation F K).ρ (conj e₀)
  have hττ : ∀ v, τ (τ v) = v := fun v => by
    rw [← Module.End.mul_apply, ← map_mul, hs, map_one, Module.End.one_apply]
  have hρs : ∀ y : (unitsRepresentation F K).V ⊗[ULift.{u} ℤ] (Rep.of ψ).V,
      (unitsRepresentation F K ⊗ Rep.of ψ).ρ (conj e₀) y = -(τ.rTensor (Rep.of ψ).V y) := by
    intro y
    refine TensorProduct.inductionOn y (fun v ν => ?_) (fun y z hy hz => ?_)
    · change TensorProduct.map τ (ψ (conj e₀)) (v ⊗ₜ[ULift.{u} ℤ] ν) = _
      rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, hψs, TensorProduct.tmul_neg]
    · rw [map_add, map_add, hy, hz, neg_add]
  -- the norm sequence `Kˣ → Kˣ → Kˣ`, `v ↦ v / s(v)`, `w ↦ w s(w)`, is exact
  have hex : Function.Exact
      ⇑((1 : Module.End ClassFieldTheory.Local.IntegerScalars.{u}
        (unitsRepresentation F K).V) - τ)
      ⇑((1 : Module.End ClassFieldTheory.Local.IntegerScalars.{u}
        (unitsRepresentation F K).V) + τ) := by
    intro x
    constructor
    · intro hx
      have h1 : x + τ x = 0 := hx
      obtain ⟨v, hv⟩ := exists_eq_div_conj F K e₀ (Additive.toMul x)
        (congrArg Additive.toMul h1)
      exact ⟨Additive.ofMul v, Additive.toMul.injective hv.symm⟩
    · rintro ⟨v, rfl⟩
      rw [LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
        map_sub, hττ]
      abel
  have hexX := Module.Flat.rTensor_exact (Rep.of ψ).V hex
  obtain ⟨x, hxa⟩ : ∃ x : (unitsRepresentation F K ⊗ Rep.of ψ).V, (e x).toMul = a :=
    ⟨e.symm (Additive.ofMul a), by simp only [LinearEquiv.apply_symm_apply, toMul_ofMul]⟩
  have hfixx : (unitsRepresentation F K ⊗ Rep.of ψ).ρ (conj e₀) x = x :=
    e.injective (Additive.toMul.injective (by rw [he, hxa, ha]))
  have hker : LinearMap.rTensor (Rep.of ψ).V (1 + τ) x = 0 := by
    rw [LinearMap.rTensor_add, Module.End.one_eq_id, LinearMap.rTensor_id, LinearMap.add_apply,
      LinearMap.id_apply]
    have h := hρs x
    rw [hfixx, eq_neg_iff_add_eq_zero] at h
    exact h
  obtain ⟨y, hy⟩ : ∃ y : (unitsRepresentation F K ⊗ Rep.of ψ).V,
      LinearMap.rTensor (Rep.of ψ).V (1 - τ) y = x := (hexX x).1 hker
  have hy' : (unitsRepresentation F K ⊗ Rep.of ψ).ρ (conj e₀) y + y = x := by
    rw [hρs y, ← hy, LinearMap.rTensor_sub, Module.End.one_eq_id, LinearMap.rTensor_id,
      LinearMap.sub_apply, LinearMap.id_apply, sub_eq_neg_add]
  refine ⟨(e y).toMul, ?_⟩
  rw [← hxa, ← hy', hadd, he]

open ArchimedeanGalois in
/-- **Real case.** Over `F ≅ ℝ`, every `2`-cocycle of `Gal(K/F)` in the `K`-points of an
anisotropic torus is a coboundary. -/
theorem isTwoCoboundary_of_real (e₀ : F ≃+* ℝ) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (hTa : IsAnisotropic T.toGrp)
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → affinePoints T.toGrp (CommAlgCat.of F K)}
    (hc : IsTwoCocycle c) : IsTwoCoboundary c := by
  have := discreteTopology_of_archimedean (K := K) (Or.inl ⟨e₀⟩)
  have hs : conj (K := K) e₀ * conj e₀ = 1 := conj_mul_self e₀
  rw [isTwoCoboundary_iff_orderTwoValue (eq_one_or_eq_conj e₀) (conj_ne_one e₀) hs hc]
  exact exists_eq_conj_smul_mul F K e₀ T hT hTa _ (hc.smul_orderTwoValue hs)

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local in
/-- **`H²(Γ, T(K)) = 0`** for an anisotropic torus `T` over a local field `F` (a field carrying a
local invariant, `IsLocalInvariant`): every locally constant `2`-cocycle of `Gal(K/F)` in `T(K)`
is the coboundary of a locally constant `1`-cochain. -/
theorem isTwoCoboundary_of_isAnisotropic
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} (hinv : IsLocalInvariant F K inv)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hTa : IsAnisotropic T.toGrp)
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → affinePoints T.toGrp (CommAlgCat.of F K)}
    (hc : IsTwoCocycle c) : IsTwoCoboundary c := by
  cases hinv with
  | nonarchimedean v t hF h0 =>
    let := v
    let := t
    have : IsNonarchimedeanLocalField F := hF
    exact isTwoCoboundary_of_nonarchimedean F K T hT hTa hc
  | archimedean hF =>
    rcases hF with hF | hF
    · obtain ⟨e₀⟩ := hF
      exact isTwoCoboundary_of_real F K e₀ T hT hTa hc
    · obtain ⟨e₀⟩ := hF
      exact isTwoCoboundary_of_forall_eq_one (ArchimedeanGalois.eq_one_of_complex e₀) c

end Tensor

end Langlands.Endoscopy.Rigid.AnisotropicTorusH2
