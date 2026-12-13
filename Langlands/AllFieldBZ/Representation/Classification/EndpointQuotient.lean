import Langlands.AllFieldBZ.Representation.Classification.EndpointChamber
import Langlands.AllFieldBZ.Representation.Jacquet.CanonicalLiftBijectivityProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.QuasicuspidalEmbeddingProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.DualAveraging
import Langlands.Representation.Parabolic.NormalizedJacquetAdmissibilityProof
import Langlands.Representation.CuspidalSupport.CentralShift
import Langlands.Representation.Smooth.Admissibility.CoefficientQuotient

/-! # Irreducible quotients detecting a central eigenvalue of the Jacquet module

The admissibility argument adapts `NormalizedJacquetAdmissibilityProof`.
Finite generation and a central shift give a simple quotient. -/

noncomputable section

namespace Langlands.AllFieldBZ.Endpoint
open Langlands.GeneralLinear Langlands.Parabolic Filter Topology
open Langlands.CuspidalSupport.QuasicuspidalEmbedding (isIrreducible_of_isCoatom
  mem_span_orbit nontrivial_of_isIrreducible)

universe uG uF uV
section Admissible
variable (F : LocalFieldPackage.{uF})
    (T : F.TopologicalData) {n : ℕ} (B : GeneralLinear.BlockShape n)
    (V : Type uV) [AddCommGroup V] [Module ℂ V]

/-- The existing quotient comparison intertwines the actual product and embedded
Levi actions. -/
theorem jacquetModuleEquiv_leviCoinvariants
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)
    (m : B.Levi F.Carrier) (v : B.JacquetModule ρ) :
    B.jacquetModuleEquiv ρ (leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype) m v) =
      Langlands.Jacquet.action ρ (B.unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        (B.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier)
        (B.leviEquiv F.Carrier m) (B.jacquetModuleEquiv ρ v) := by
  obtain ⟨w, rfl⟩ := B.jacquetMk_surjective ρ v
  rfl

/-- Smoothness of the actual untwisted product-Levi quotient. -/
theorem isSmooth_leviCoinvariants :
    letI := T.topology
    ∀ (ρ : Representation ℂ (GeneralLinear n F.Carrier) V), IsSmooth ρ →
      IsSmooth (leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype)) := by
  let := T.topology
  intro ρ hρ v
  obtain ⟨w, rfl⟩ := B.jacquetMk_surjective ρ v
  obtain ⟨K, hK⟩ := hρ w
  refine ⟨K.comap (T.blockLeviEmbedding B).toMonoidHom (T.blockLeviEmbedding B).continuous, ?_⟩
  intro m
  change B.jacquetMk ρ (ρ (B.leviEmbedding F.Carrier m.val) w) = B.jacquetMk ρ w
  exact congrArg (B.jacquetMk ρ) (hK ⟨_, m.property⟩)

omit V [AddCommGroup V] [Module ℂ V] in
/-- A small ambient Iwahori subgroup has Levi intersection inside any prescribed
open subgroup of the product Levi. -/
theorem exists_iwahori_levi_subset :
    letI := T.topology
    ∀ L : OpenSubgroup (B.Levi F.Carrier),
      ∃ K : OpenSubgroup (GeneralLinear n F.Carrier),
        IsCompact (K : Set (GeneralLinear n F.Carrier)) ∧
        B.HasBlockIwahoriFactorization_allFieldBZ T K ∧
        ∀ m : B.leviSubgroup F.Carrier, (m : GeneralLinear n F.Carrier) ∈ K →
          (B.leviEquiv F.Carrier).symm m ∈ L := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro L
  have hL : ((B.leviEquiv F.Carrier).symm ⁻¹' (L : Set (B.Levi F.Carrier))) ∈
      𝓝 (1 : B.leviSubgroup F.Carrier) :=
    ((L.isOpen.preimage (B.leviEquivContinuous F.Carrier).symm.continuous).mem_nhds
      (by simp))
  rw [nhds_subtype_eq_comap] at hL
  obtain ⟨U, hU, hUL⟩ := mem_comap.mp hL
  obtain ⟨K, hK, hKU, hfac⟩ := exists_compactOpenSubgroup_forall_hasBlockIwahoriFactorization T hU
  exact ⟨K, hK, hfac B, fun m hm => hUL (hKU hm)⟩

/-- Admissibility of the actual untwisted product-Levi quotient. -/
theorem isAdmissible_leviCoinvariants (a : Fin B.length → F.Carrierˣ)
    (has : B.IsStrictlyContracting_allFieldBZ T a) :
    letI := T.topology
    ∀ (ρ : Representation ℂ (GeneralLinear n F.Carrier) V), IsAdmissible ρ →
      IsAdmissible (leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype)) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro ρ hρ
  refine ⟨isSmooth_leviCoinvariants F T B V ρ hρ.1, ?_⟩
  intro L
  obtain ⟨K, hK, hfac, hKL⟩ := exists_iwahori_levi_subset F T B L
  let : FiniteDimensional ℂ (fixedVectors ρ K.toSubgroup) := hρ.2 K
  let σ := Langlands.Jacquet.action ρ (B.unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
    (B.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier)
  let J := K.toSubgroup.comap (B.leviSubgroup F.Carrier).subtype
  let f := Langlands.Jacquet.stableImageJacquetMap ρ hρ.1 K hK (B.blockScalar F.Carrier a)
    (B.unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
    (B.leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier)
  have hf : Function.Bijective f :=
    Jacquet.blockStableImageJacquetBijective F T B V ρ hρ K hK hfac a has
  let : FiniteDimensional ℂ (fixedVectors σ J) :=
    Module.Finite.of_surjective f hf.2
  let E := B.jacquetModuleEquiv ρ
  let g : fixedVectors (leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype))
      L.toSubgroup →ₗ[ℂ] fixedVectors σ J :=
    ((E.toLinearMap.comp (fixedVectors
      (leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype)) L.toSubgroup).subtype)).codRestrict
      (fixedVectors σ J) (by
        intro v m
        have hm := hKL m.val m.property
        have hv := v.property ⟨(B.leviEquiv F.Carrier).symm m.val, hm⟩
        have h := congrArg E hv
        change B.jacquetModuleEquiv ρ
          (leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype)
            ((B.leviEquiv F.Carrier).symm m.val) v.val) = E v.val at h
        rw [jacquetModuleEquiv_leviCoinvariants, MulEquiv.apply_symm_apply] at h
        exact h)
  apply Module.Finite.of_injective g
  intro v w h
  apply Subtype.ext
  apply E.injective
  exact congrArg Subtype.val h

variable {V}

/-- On every quotient class, the inverse-half twist of the product-Levi
coinvariants acts as the normalized Jacquet action. -/
theorem twist_inverseHalfCharacter_leviCoinvariants_apply
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (m : B.Levi F.Carrier)
    (x : B.JacquetModule ρ) :
    twist (Langlands.Jacquet.inverseHalfCharacter (T.leviModulus B))
        (leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype)) m x =
      T.normalizedJacquet B ρ m x := by
  obtain ⟨v, rfl⟩ := B.jacquetMk_surjective ρ x
  rw [T.normalizedJacquet_mk]
  change (Langlands.Jacquet.inverseHalfCharacter (T.leviModulus B) m : ℂ) •
      leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype) m (B.jacquetMk ρ v) = _
  rw [Langlands.Jacquet.inverseHalfCharacter_apply, leviCoinvariants_mk]
  rfl

/-- The inverse-half twist of the product-Levi coinvariants is the normalized
Jacquet representation. -/
theorem twist_inverseHalfCharacter_leviCoinvariants
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) :
    twist (Langlands.Jacquet.inverseHalfCharacter (T.leviModulus B))
        (leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype)) =
      T.normalizedJacquet B ρ :=
  MonoidHom.ext fun m => LinearMap.ext fun x =>
    twist_inverseHalfCharacter_leviCoinvariants_apply F T B ρ m x

/-- The normalized Jacquet module of an admissible representation is admissible. -/
theorem isAdmissible_normalizedJacquet (a : Fin B.length → F.Carrierˣ)
    (has : B.IsStrictlyContracting_allFieldBZ T a)
    (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) :
    letI := T.topology
    IsAdmissible ρ → IsAdmissible (T.normalizedJacquet B ρ) := by
  let := T.topology
  intro hρ
  have h : IsAdmissible (twist (Langlands.Jacquet.inverseHalfCharacter (T.leviModulus B))
      (leviCoinvariants B (ρ.comp (B.parabolic F.Carrier).subtype))) :=
    (isAdmissible_twist_iff _ _
      (Langlands.Jacquet.isOpen_ker_inverseHalfCharacter (T.leviModulus B)
        (T.isOpen_ker_leviModulus B))).mpr (isAdmissible_leviCoinvariants F T B V a has ρ hρ)
  rwa [twist_inverseHalfCharacter_leviCoinvariants F T B ρ] at h

end Admissible

section Quotient
variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Finite generation makes the lattice of subrepresentations coatomic. -/
theorem isCoatomic_of_generators (ρ : Representation ℂ G V)
    (s : Finset V) (hs : ∀ S : Subrepresentation ρ, (∀ v ∈ s, v ∈ S) → S = ⊤) :
    IsCoatomic (Subrepresentation ρ) := by
  classical
  let t : Finset ρ.asModule := s.image fun v => (show ρ.asModule from v)
  let N : Submodule (MonoidAlgebra ℂ G) ρ.asModule :=
    Submodule.span (MonoidAlgebra ℂ G) (t : Set ρ.asModule)
  have hN : Subrepresentation.ofSubmodule' N = ⊤ := by
    apply hs
    intro v hv
    rw [Subrepresentation.mem_ofSubmodule'_iff]
    apply Submodule.subset_span
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv)
  have hNtop : N = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hx : (show V from x) ∈ Subrepresentation.ofSubmodule' N := by
      rw [hN]
      exact Submodule.mem_top
    exact hx
  have hfin : Module.Finite (MonoidAlgebra ℂ G) ρ.asModule := ⟨⟨t, hNtop⟩⟩
  have hco : IsCoatomic (Subrepresentation ρ) :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)).isCoatomic_iff.mpr
      inferInstance
  exact hco

/-- A central eigenvalue survives in a simple quotient. -/
theorem simple_quotient (A : SmoothRep.{0,uG,uV} ℂ G) (hadm : A.IsAdmissible)
    (hG : ∀ H : OpenSubgroup G, ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧ K ≤ H)
    (hco : IsCoatomic (Subrepresentation A.representation))
    (z : Subgroup.center G) (c : ℂ) (v : A) (hv : v ≠ 0)
    (he : A.representation z v = c • v) :
    ∃ (D : SmoothRep.{0,uG,uV} ℂ G) (q : A.representation.IntertwiningMap D.representation),
      Function.Surjective q ∧ D.IsIrreducible ∧ D.IsAdmissible ∧
      ∀ w : D, D.representation z w = c • w := by
  let f := SmoothRep.hom (SmoothRep.centralShift A z c)
  have hproper : f.range ≠ ⊤ := by
    intro h
    have hsurj : Function.Surjective f := fun y => by
      have hy : y ∈ f.range := by rw [h]; exact Submodule.mem_top
      exact hy
    obtain ⟨L, hL⟩ := A.isSmooth v
    obtain ⟨K, hK, hKL⟩ := hG L
    let : FiniteDimensional ℂ (fixedVectors A.representation K.toSubgroup) := hadm.2 K
    have hinj : Function.Injective (fixedVectorsMap f K.toSubgroup) :=
      LinearMap.injective_iff_surjective.mpr
      (fixedVectorsMap_surjective_of_complexAlgebra f hsurj A.isSmooth K hK)
    let x : fixedVectors A.representation K.toSubgroup := ⟨v, fun k => hL ⟨_, hKL k.property⟩⟩
    have hx : x = 0 := by
      apply hinj
      rw [map_zero]
      apply Subtype.ext
      exact sub_eq_zero.mpr he
    exact hv (congrArg Subtype.val hx)
  obtain ⟨S, hS, hle⟩ := (hco.eq_top_or_exists_le_coatom f.range).resolve_left hproper
  let D := SmoothRep.quotient A S
  let q : A.representation.IntertwiningMap D.representation := SmoothRep.hom (SmoothRep.mkQ A S)
  have hq : Function.Surjective q := SmoothRep.mkQ_surjective A S
  have hker : ∀ x, q x = 0 ↔ x ∈ S := fun x => Submodule.Quotient.mk_eq_zero _
  refine ⟨D, q, hq, isIrreducible_of_isCoatom q hq S hS hker,
    isAdmissible_of_surjective_coefficients hG q hq hadm, ?_⟩
  intro w
  obtain ⟨x, rfl⟩ := hq w
  have hx : q (A.representation z x - c • x) = 0 := (hker _).mpr (hle (show f x ∈ f.range from ⟨x, rfl⟩))
  rwa [map_sub, map_smul, Representation.IntertwiningMap.isIntertwining _ _ q, sub_eq_zero] at hx

end Quotient

end Langlands.AllFieldBZ.Endpoint
