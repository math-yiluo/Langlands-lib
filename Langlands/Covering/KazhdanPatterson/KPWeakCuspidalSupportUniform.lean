import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupport
import Langlands.Covering.KazhdanPatterson.KPUniformTensorPermutation
import Langlands.Covering.KazhdanPatterson.KPUniformWeylCosets
import Langlands.Covering.KazhdanPatterson.KPCuspidalSupportProof
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductFactorsProof
import Langlands.Representation.Geometric.BlockDivisibility
import Langlands.Representation.Aubert.General.ConjugationComposition

/-! # Weak cuspidal supports of subrepresentations of uniform cuspidal inductions

Let `π` be an irreducible genuine representation of the cover of `GL_{kd}(F)` that embeds into
the normalized induction of an irreducible quasicuspidal metaplectic tensor product
`(ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω` along the uniform block shape `(d, …, d)`. Then the multiset
`[ρ₁] + ⋯ + [ρₖ]` of weak equivalence classes is the only weak cuspidal support of `π`
(`IsKPWeakCuspidalSupport.eq_of_uniform`), and it is one (`isKPWeakCuspidalSupport_of_uniform`).
The same holds for any block shape all of whose blocks have size `d`
(`IsKPWeakCuspidalSupport.eq_of_size_eq`).

This is the uniqueness of the weak cuspidal support of Kaplan, Lapid and Zou, §5.4, in the case
where one cuspidal datum of `π` has blocks of equal size. The proof combines the uniqueness of
the cuspidal datum up to association (`kpCuspidalSupport`), the fact that a standard Levi
conjugate to a uniform one has the same shape, the decomposition of a Weyl transporter of a
uniform covered Levi into a block reordering and a Levi element, the transport of uniform
metaplectic tensor products along block reorderings, and the fact that a metaplectic tensor
product determines its factors up to weak equivalence. The last fact is taken as the
hypothesis `KPTensorFactorsFor` for a general family of cocycles;
`kpTensorFactorsFor_of_kp` supplies it for the Kazhdan–Patterson cocycles. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape permutation)
open CuspidalSupport Geometric
open Aubert.General (conjugationFunctor conjugationEquiv conjugationMembership_inner
  conjugationMembership_mul conjugationFunctorCompIsoApp conjugationFunctorInnerIso)
open NormalizedTwoCocycle.Extension (inl projection projection_inl projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

section Congr

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {M N : Subgroup G}

/-- Transport along equal conjugating elements gives isomorphic representations. -/
def conjugationFunctorCongrIso {g g' : G} (h : g = g')
    (hg : ∀ x : G, x ∈ N ↔ g⁻¹ * x * g ∈ M) (hg' : ∀ x : G, x ∈ N ↔ g'⁻¹ * x * g' ∈ M)
    (A : SmoothRep.{0, u, u} ℂ M) :
    (conjugationFunctor g hg).obj A ≅ (conjugationFunctor g' hg').obj A := by
  subst h
  exact Iso.refl _

end Congr

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- A metaplectic tensor product determines its factors up to weak equivalence, for the family
of covers `(K s).pointwiseMul (determinantTwist H c)`: if one genuine representation `τ` of the
covered Levi of a block shape `B` is a metaplectic tensor product both of irreducible `π i` and
of irreducible `π' i`, then `[π i] = [π' i]` for every block `i`. For the Kazhdan–Patterson
cocycles this is `KPMetaplecticTensorProductFactorsStatement` (`kpTensorFactorsFor_of_kp`). -/
def KPTensorFactorsFor : Prop :=
  ∀ {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (m m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (π π' : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hπ' : ∀ i, letI := (D (B.size i)).topology; (π' i).obj.IsIrreducible)
    (ω ω' : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B),
    IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m hA
        (fun i => D (B.size i)) hB π ω τ →
      IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m' hA
        (fun i => D (B.size i)) hB π' ω' τ →
      ∀ i, kpWeakClassOf hn K H c D ε (π i) (hπ i) = kpWeakClassOf hn K H c D ε (π' i) (hπ' i)

/-- The multiset of weak equivalence classes of the factors of a uniform cuspidal datum is a
weak cuspidal support of every representation embedding into its normalized induction. -/
theorem isKPWeakCuspidalSupport_of_uniform {k d : ℕ} (hd : 0 < d) (hk : 0 < k)
    (π : KPGenuineSmoothRep.{u, u} (𝒢 (k * d)) (D (k * d)).topology ε)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform k d hd)
        (fun i => K ((BlockShape.uniform k d hd).size i)) H c)
      (𝒢 (k * d)) (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.uniform k d hd).leviEmbedding F))
    (ω : Subgroup.center (𝒢 (k * d)).Extension →* ℂˣ)
    (ρs : ∀ i : Fin (BlockShape.uniform k d hd).length,
      KPGenuineSmoothRep.{u, u} (𝒢 ((BlockShape.uniform k d hd).size i))
        (D ((BlockShape.uniform k d hd).size i)).topology ε)
    (hρs : ∀ i, letI := (D ((BlockShape.uniform k d hd).size i)).topology; (ρs i).obj.IsIrreducible)
    (ρ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (k * d)) (D (k * d)).topology ε
      (BlockShape.uniform k d hd))
    (hρ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform k d hd) n (𝒢 (k * d)) hn
      (D (k * d)) ε (fun i => K ((BlockShape.uniform k d hd).size i)) H c m hA
      (fun i => D ((BlockShape.uniform k d hd).size i)) hk ρs ω ρ)
    (hcusp : letI := (D (k * d)).topology
      IsKPLeviQuasicuspidal (𝒢 (k * d)) (D (k * d)) hn (BlockShape.uniform k d hd)
        ρ.obj.representation)
    (hsub : letI := (D (k * d)).topology; π.obj.IsSubrepresentation
      ((kpNormalizedInduction (𝒢 (k * d)) (D (k * d)) hn ε (BlockShape.uniform k d hd)).obj ρ).obj) :
    IsKPWeakCuspidalSupport hn hA K H c D ε π
      (Multiset.map (fun i => kpWeakClassOf hn K H c D ε (ρs i) (hρs i)) Finset.univ.val) :=
  ⟨BlockShape.uniform k d hd, hk, m, ω, ρs, hρs, ρ, hρ, hcusp, hsub, rfl⟩

set_option maxHeartbeats 1000000 in
/-- Uniqueness of the weak cuspidal support in the uniform case: if an irreducible `π` embeds
into the normalized induction of an irreducible quasicuspidal metaplectic tensor product
`(ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω` along the uniform shape `(d, …, d)`, then every weak cuspidal support of `π`
equals `[ρ₁] + ⋯ + [ρₖ]`. -/
theorem IsKPWeakCuspidalSupport.eq_of_uniform (hfac : KPTensorFactorsFor hn hA K H c D ε)
    {k d : ℕ} (hd : 0 < d) (hk : 0 < k)
    (π : KPGenuineSmoothRep.{u, u} (𝒢 (k * d)) (D (k * d)).topology ε)
    (hπ : letI := (D (k * d)).topology; π.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform k d hd)
        (fun i => K ((BlockShape.uniform k d hd).size i)) H c)
      (𝒢 (k * d)) (MonoidHom.id (rootsOfUnity n F)) ((BlockShape.uniform k d hd).leviEmbedding F))
    (ω : Subgroup.center (𝒢 (k * d)).Extension →* ℂˣ)
    (ρs : ∀ i : Fin (BlockShape.uniform k d hd).length,
      KPGenuineSmoothRep.{u, u} (𝒢 ((BlockShape.uniform k d hd).size i))
        (D ((BlockShape.uniform k d hd).size i)).topology ε)
    (hρs : ∀ i, letI := (D ((BlockShape.uniform k d hd).size i)).topology; (ρs i).obj.IsIrreducible)
    (ρ : KPGenuineLeviSmoothRep.{u, u} (𝒢 (k * d)) (D (k * d)).topology ε
      (BlockShape.uniform k d hd))
    (hρ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform k d hd) n (𝒢 (k * d)) hn
      (D (k * d)) ε (fun i => K ((BlockShape.uniform k d hd).size i)) H c m hA
      (fun i => D ((BlockShape.uniform k d hd).size i)) hk ρs ω ρ)
    (hcusp : letI := (D (k * d)).topology
      IsKPLeviQuasicuspidal (𝒢 (k * d)) (D (k * d)) hn (BlockShape.uniform k d hd)
        ρ.obj.representation)
    (hsub : letI := (D (k * d)).topology; π.obj.IsSubrepresentation
      ((kpNormalizedInduction (𝒢 (k * d)) (D (k * d)) hn ε (BlockShape.uniform k d hd)).obj ρ).obj)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε π S) :
    S = Multiset.map (fun i => kpWeakClassOf hn K H c D ε (ρs i) (hρs i)) Finset.univ.val := by
  let : TopologicalSpace (𝒢 (k * d)).Extension := (D (k * d)).topology
  let : IsTopologicalGroup (𝒢 (k * d)).Extension := (D (k * d)).isTopologicalGroup
  obtain ⟨C, hC, m'', ω'', ρs'', hρs'', ρ'', hρ'', hcusp'', hsub'', rfl⟩ := hS
  -- the two cuspidal data of `π` are associated
  have hcommon : ∃ τ : SmoothRep.{0, u, u} ℂ (𝒢 (k * d)).Extension,
      τ.IsIrreducible ∧
        SmoothRep.IsSubquotient τ
          ((kpNormalizedInduction (𝒢 (k * d)) (D (k * d)) hn ε (BlockShape.uniform k d hd)).obj
            ρ).obj ∧
        SmoothRep.IsSubquotient τ ((kpNormalizedInduction (𝒢 (k * d)) (D (k * d)) hn ε C).obj ρ'').obj :=
    ⟨π.obj, hπ, SmoothRep.IsSubrepresentation.isSubquotient hsub,
      SmoothRep.IsSubrepresentation.isSubquotient hsub''⟩
  have hassoc : KPCuspidalDataAssociated (𝒢 (k * d)) (D (k * d)) (BlockShape.uniform k d hd) C
      ρ.obj ρ''.obj :=
    (((kpCuspidalSupport F (k * d) n (𝒢 (k * d)) (D (k * d)) hn ε).2 _ C ρ ρ'' hρ.1 hcusp
      hρ''.1 hcusp'').out 3 1).mp hcommon
  obtain ⟨w, g, hw, hgL, ⟨E⟩⟩ := hassoc
  -- the shape `C` is uniform
  have hconj : ConjugatesLevi (F := F) (BlockShape.uniform k d hd) C w := by
    unfold ConjugatesLevi
    ext x
    rw [Subgroup.mem_map_equiv]
    change (permutation (k * d) F w)⁻¹ * x * permutation (k * d) F w ∈
        (BlockShape.uniform k d hd).leviSubgroup F ↔ x ∈ C.leviSubgroup F
    obtain ⟨y, rfl⟩ := projection_surjective (𝒢 (k * d)) x
    have hy := hgL y
    change projection (𝒢 (k * d)) y ∈ C.leviSubgroup F ↔
      projection (𝒢 (k * d)) (g⁻¹ * y * g) ∈ (BlockShape.uniform k d hd).leviSubgroup F at hy
    rw [map_mul, map_mul, map_inv, hw] at hy
    exact hy.symm
  have hUC : BlockShape.uniform k d hd = C :=
    eq_shape_of_uniform_conjugatesLevi (fun _ => rfl) hconj
  subst hUC
  -- `g` is a block reordering times a Levi element
  have hshape : kpRootShape (k * d)
      (BlockShape.leviRootSubsetEquiv (k * d) (BlockShape.uniform k d hd)) =
        BlockShape.uniform k d hd := kpRootShape_leviRootSubsetEquiv _ _
  have hL : kpStandardLevi (𝒢 (k * d))
      (BlockShape.leviRootSubsetEquiv (k * d) (BlockShape.uniform k d hd)) =
        leviPreimage (BlockShape.uniform k d hd) (𝒢 (k * d)) := by
    rw [kpStandardLevi, hshape]
  obtain ⟨e, he⟩ := exists_kpUniformPermutationLift_inv_mul_mem hd (𝒢 (k * d)) g ⟨w, hw⟩
    (by rw [hL]; exact hgL)
  rw [hL] at he
  set t := kpUniformPermutationLift hd (𝒢 (k * d)) e with ht
  let ℓ : leviPreimage (BlockShape.uniform k d hd) (𝒢 (k * d)) := ⟨g⁻¹ * t, he⟩
  have htn := kpUniformPermutationLift_normalizes hd (𝒢 (k * d)) e
  -- the conjugate of `ρ` by `t` is isomorphic to `ρ''`
  let E' : (kpGenuineLeviConjugate (BlockShape.uniform k d hd) (𝒢 (k * d)) (D (k * d)) ε t htn
      ρ).obj ≅ ρ''.obj :=
    conjugationFunctorCongrIso (show t = g * (ℓ : (𝒢 (k * d)).Extension) by simp [ℓ]) htn
        (conjugationMembership_mul (ℓ : (𝒢 (k * d)).Extension) g (conjugationMembership_inner ℓ)
          hgL) ρ.obj ≪≫
      (conjugationFunctorCompIsoApp (ℓ : (𝒢 (k * d)).Extension) g
        (conjugationMembership_inner ℓ) hgL ρ.obj).symm ≪≫
      (conjugationFunctor g hgL).mapIso (conjugationFunctorInnerIso ℓ ρ.obj) ≪≫ E
  have hperm := IsGenuineMetaplecticTensorProduct.uniform_permutation (hd := hd)
    (σ := 𝒢 (k * d)) (D := D (k * d)) (hn := hn) (ε := ε) (K := K d) (H := H) (c := c) (m := m)
    (hexp := hA) (hk := hk) (D₀ := D d) ρs ω ρ hρ e t
    (projection_kpUniformPermutationLift hd (𝒢 (k * d)) e) htn
  have hperm'' := IsGenuineMetaplecticTensorProduct.of_iso (i := ObjectProperty.isoMk _ E')
    (h := hperm)
  have hcl := fun i => hfac (BlockShape.uniform k d hd) hk m m'' (fun i => ρs (e i)) ρs''
    (fun i => hρs (e i)) hρs'' ω ω'' ρ'' hperm'' hρ'' i
  let e' : Equiv.Perm (Fin (BlockShape.uniform k d hd).length) := e
  calc Multiset.map (fun i => kpWeakClassOf hn K H c D ε (ρs'' i) (hρs'' i)) Finset.univ.val
      = Multiset.map (fun i => kpWeakClassOf hn K H c D ε (ρs (e' i)) (hρs (e' i)))
          Finset.univ.val := by
        congr 1
        funext i
        exact (hcl i).symm
    _ = Multiset.map (fun i => kpWeakClassOf hn K H c D ε (ρs i) (hρs i))
          (Multiset.map e' Finset.univ.val) := by
        rw [Multiset.map_map]
        rfl
    _ = _ := by rw [Multiset.map_univ_val_equiv]

/-- Uniqueness of the weak cuspidal support when one cuspidal datum has blocks of equal size:
if an irreducible `π` embeds into the normalized induction of an irreducible quasicuspidal
metaplectic tensor product `(ρ₁ ⊗ ⋯ ⊗ ρₖ)_ω` along a block shape `B` all of whose blocks have
size `d`, then every weak cuspidal support of `π` equals `[ρ₁] + ⋯ + [ρₖ]`. -/
theorem IsKPWeakCuspidalSupport.eq_of_size_eq (hfac : KPTensorFactorsFor hn hA K H c D ε)
    {r d : ℕ} (hd : 0 < d) (B : BlockShape r) (hB : 0 < B.length) (hBd : ∀ i, B.size i = d)
    (π : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε)
    (hπ : letI := (D r).topology; π.obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (ρs : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε)
    (hρs : ∀ i, letI := (D (B.size i)).topology; (ρs i).obj.IsIrreducible)
    (ρ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (hρ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m hA
      (fun i => D (B.size i)) hB ρs ω ρ)
    (hcusp : letI := (D r).topology
      IsKPLeviQuasicuspidal (𝒢 r) (D r) hn B ρ.obj.representation)
    (hsub : letI := (D r).topology; π.obj.IsSubrepresentation
      ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj ρ).obj)
    {S : Multiset (KPWeakClass hn K H c D ε)}
    (hS : IsKPWeakCuspidalSupport hn hA K H c D ε π S) :
    S = Multiset.map (fun i => kpWeakClassOf hn K H c D ε (ρs i) (hρs i)) Finset.univ.val := by
  obtain ⟨k, hk⟩ : ∃ k, B.length = k := ⟨_, rfl⟩
  have hr : r = k * d := by
    rw [← B.sum_eq]
    simp only [hBd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hk]
  subst hr
  have hBU : B = BlockShape.uniform k d hd :=
    TotalConjugatingCount.shape_ext hk (fun j => hBd j)
  subst hBU
  exact IsKPWeakCuspidalSupport.eq_of_uniform hn hA K H c D ε hfac hd hB π hπ m ω ρs hρs ρ hρ
    hcusp hsub hS

end Family

/-- The Kazhdan–Patterson cocycles with parameter `c` satisfy `KPTensorFactorsFor`, by
`KPMetaplecticTensorProductFactorsStatement`. -/
theorem kpTensorFactorsFor_of_kp
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (c : ℤ)
    (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
    (D : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    KPTensorFactorsFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε := by
  intro r B hB m m' π π' hπ hπ' ω ω' τ h h' i
  exact congrArg (Sigma.mk (B.size i)) (Quotient.sound
    (kpMetaplecticTensorProductFactors F n hζ hn hA H hH c hc ψ hψ D ε B hB m m' π π' hπ hπ'
      ω ω' τ h h' i))

end Langlands.KazhdanPatterson
