import Langlands.AllFieldBZ.Representation.Classification.EndpointQuotient
import Langlands.AllFieldBZ.Representation.CuspidalSupport.LeviAdmissibleFactorizationProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.InducedJacquetEvaluation
import Langlands.AllFieldBZ.Representation.Induction.BlockFactors
import Langlands.Representation.Classification.ConstituentRelations

/-! # From compression to an irreducible inducing family

A nonzero eigenvalue survives in the stable image and hence in the normalized
Jacquet module after the inverse half-modulus correction. -/

noncomputable section

namespace Langlands.AllFieldBZ.Endpoint
open Langlands.GeneralLinear
open Langlands.Classification (HasScalarCharacter IsIrreducibleSubrepresentation)
open Langlands.Jacquet (compressedAction stableImage mem_stableImage stableImageJacquetMap mk)
open Langlands.CuspidalSupport.QuasicuspidalEmbedding (mem_span_orbit nontrivial_of_isIrreducible)

universe uF uV
variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData) {n : ℕ} (B : BlockShape n)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The projection of a compressed vector is the translation of its projection. -/
theorem compressed_mk :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (hs : IsSmooth ρ)
      (K : OpenSubgroup (GeneralLinear n F.Carrier)) (hK : IsCompact (K : Set (GeneralLinear n F.Carrier))),
      B.HasBlockIwahoriFactorization_allFieldBZ T K →
      ∀ a : Fin B.length → F.Carrierˣ, B.IsWeaklyContracting_allFieldBZ T a →
      ∀ x : fixedVectors ρ K.toSubgroup,
        B.jacquetMk ρ (compressedAction ρ hs K hK (B.blockScalar F.Carrier a) x : V) =
          B.jacquetMk ρ (ρ (B.blockScalar F.Carrier a) x) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro ρ hs K hK hfac a ha x
  apply (B.jacquetModuleEquiv ρ).injective
  exact Jacquet.blockCompressedAction_mk F T n B V ρ hs K hK hfac a ha x

/-- A nonzero eigenvalue is visible on the normalized Jacquet module. -/
theorem compression_eigenvalue :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (hadm : IsAdmissible ρ)
      (K : OpenSubgroup (GeneralLinear n F.Carrier)) (hK : IsCompact (K : Set (GeneralLinear n F.Carrier))),
      B.HasBlockIwahoriFactorization_allFieldBZ T K →
      ∀ a : Fin B.length → F.Carrierˣ, B.IsStrictlyContracting_allFieldBZ T a →
      ∀ (μ : ℂ) (x : fixedVectors ρ K.toSubgroup), x ≠ 0 → μ ≠ 0 →
      compressedAction ρ hadm.1 K hK (B.blockScalar F.Carrier a) x = μ • x →
      ∃ y : B.JacquetModule ρ, y ≠ 0 ∧
        T.normalizedJacquet B ρ (B.blockScalarLevi F.Carrier a) y =
          ((((T.leviHalfModulus B (B.blockScalarLevi F.Carrier a))⁻¹ : ℂˣ) : ℂ) * μ) • y := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro ρ hadm K hK hfac a ha μ x hx hμ0 hμ
  let g := B.blockScalar F.Carrier a
  let A := compressedAction ρ hadm.1 K hK g
  have hpow : ∀ r : ℕ, (A ^ r) x = μ ^ r • x := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ, Module.End.mul_apply]
      change A x = μ • x at hμ
      rw [hμ, map_smul, ih, smul_smul, pow_succ, mul_comm]
  have hxs : x ∈ stableImage ρ hadm.1 K hK g := by
    rw [mem_stableImage]
    intro r
    refine ⟨(μ ^ r)⁻¹ • x, ?_⟩
    change (A ^ r) _ = _
    rw [map_smul, hpow, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hμ0), one_smul]
  have hbij := Jacquet.blockStableImageJacquetBijective F T B V ρ hadm K hK hfac a ha
  let J := stableImageJacquetMap ρ hadm.1 K hK g (B.unipotentSubgroup F.Carrier)
    (B.leviSubgroup F.Carrier) (B.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier)
  refine ⟨B.jacquetMk ρ x, ?_, ?_⟩
  · intro h
    have h' : J ⟨x, hxs⟩ = 0 := Subtype.ext (by
      change B.jacquetModuleEquiv ρ (B.jacquetMk ρ x) = 0
      rw [h, map_zero])
    have h0 := (injective_iff_map_eq_zero J).mp hbij.1 _ h'
    exact hx (congrArg Subtype.val h0)
  · rw [T.normalizedJacquet_mk_eq_inv_halfModulus, Units.smul_def]
    change _ • B.jacquetMk ρ (ρ (B.blockScalar F.Carrier a) x) = _
    rw [← compressed_mk T B ρ hadm.1 K hK hfac a ha.weak x, hμ, Submodule.coe_smul, map_smul,
      smul_smul]

/-- Split the simple Levi quotient carrying the prescribed central eigenvalue. -/
theorem factor_eigenvalue (hn : 0 < n) (a : Fin B.length → F.Carrierˣ)
    (ha : B.IsStrictlyContracting_allFieldBZ T a) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (π : SmoothRep.{0,uF,uV} ℂ (GeneralLinear n F.Carrier)), π.IsIrreducible → π.IsAdmissible →
    ∀ (c : ℂ) (y : B.JacquetModule π.representation), y ≠ 0 →
    T.normalizedJacquet B π.representation (B.blockScalarLevi F.Carrier a) y = c • y →
    ∃ (σ : ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (B.size i) F.Carrier))
      (q : (T.normalizedJacquet B π.representation).IntertwiningMap
        (B.blockTensor (fun i => (σ i).representation))),
      q ≠ 0 ∧ (∀ i, (σ i).IsIrreducible) ∧ (∀ i, (σ i).IsAdmissible) ∧
      ∀ v, B.blockTensor (fun i => (σ i).representation) (B.blockScalarLevi F.Carrier a) v = c • v := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  let := T.leviTopologicalGroup B
  intro π hi hadm c y hy he
  let J := (T.normalizedJacquetFunctor B).obj π
  have hJ : J.IsAdmissible := isAdmissible_normalizedJacquet F T B a ha π.representation hadm
  have hco : IsCoatomic (Subrepresentation J.representation) := by
    have : CompactSpace (Induction.LeftQuotient (B.parabolic F.Carrier)) :=
      Parabolic.parabolicQuotientCompact F T B
    have : Nontrivial π := nontrivial_of_isIrreducible π.representation hi
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : π)
    obtain ⟨s, hs⟩ := CuspidalSupport.QuasicuspidalEmbedding.exists_finset_generating T B π.isSmooth v₀
      (mem_span_orbit π.representation hi hv₀)
    exact isCoatomic_of_generators _ s hs
  let z : Subgroup.center (B.Levi F.Carrier) :=
    ⟨B.blockScalarLevi F.Carrier a, B.blockScalarLevi_mem_center F.Carrier a⟩
  obtain ⟨D, f, hf, hD, hDa, hDz⟩ := simple_quotient J hJ
    (fun L => CuspidalSupport.levi_exists_compact_openSubgroup_subset T B _ L.mem_nhds_one)
    hco z c y hy he
  obtain ⟨σ, hσ, hσa, ⟨e⟩⟩ := CuspidalSupport.padicLeviAdmissibleFactorization F T n hn B D hD hDa
  refine ⟨σ, e.toIntertwiningMap.comp f, ?_, hσ, hσa, ?_⟩
  · intro h0
    have : Nontrivial D := nontrivial_of_isIrreducible D.representation hD
    obtain ⟨w, hw⟩ := exists_ne (0 : D)
    obtain ⟨v, rfl⟩ := hf w
    apply hw
    apply e.injective
    rw [map_zero]
    exact DFunLike.congr_fun h0 v
  intro v
  obtain ⟨w, rfl⟩ := e.surjective v
  exact (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap z.val w).symm.trans
    (by rw [hDz, map_smul]; rfl)

end Langlands.AllFieldBZ.Endpoint
