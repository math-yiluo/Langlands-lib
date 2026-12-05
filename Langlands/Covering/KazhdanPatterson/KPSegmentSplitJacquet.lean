import Langlands.Covering.KazhdanPatterson.KPSegmentSplitCompatibility
import Langlands.Covering.KazhdanPatterson.RefinedCoveredTensorQuotient
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Covering.KazhdanPatterson.KPInductionSocleCosocleProof
import Langlands.Covering.KazhdanPatterson.KPLeviInductionCounit
import Langlands.Covering.KazhdanPatterson.KPUniformRankOneJacquet
import Langlands.Covering.KazhdanPatterson.KPTensorUniqueness
import Langlands.Covering.KazhdanPatterson.KPShapeLeviTransport
import Langlands.Representation.Classification.ArtinianSocleEmbedding
import Langlands.Covering.KazhdanPatterson.KPTensorExistence
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCuspidality
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof

/-!
# The normalized Jacquet module of `Z(Θ)` at a two-block split

Let `Θ = [a, b]_ρ` be a segment whose step is the reducibility exponent of its irreducible
quasicuspidal base, up to sign, and split it as `[a, a + l₁ - 1]_ρ` and `[a + l₁, b]_ρ`. For
representations `Z(Θ)_ω`, `Z([a, a + l₁ - 1]_ρ)` and `Z([a + l₁, b]_ρ)`, the normalized Jacquet
module of `Z(Θ)_ω` along the two-block shape `(l₁ r₀, l₂ r₀)` is a metaplectic tensor product of
the two smaller representations for `ω`.

The proof combines a generic detection statement with the segment data. Generically: if an
irreducible genuine representation `T` of the covered Levi of a shape `B` embeds in the relative
induction of a representation `X` of the covered Levi of a refinement of `B`, if `X` agrees, on
the covered standard Levi of the refinement, with a genuine `τ`, and if `Z` is the irreducible
socle of the normalized induction of `τ` with irreducible normalized Jacquet module along `B`,
then that Jacquet module is equivalent to `T`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

section Detection

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option maxHeartbeats 4000000 in
/-- Let `B` be a block shape with a refinement `S`, and `B'` a block shape with root subset `I`
such that the flattened refinement also has root subset `I`. Let `T` be an irreducible genuine
representation of the covered Levi of `B` that embeds in the normalized relative induction of a
representation `X` of the covered Levi of the flattened refinement, and let `τ` be a genuine
representation of the covered Levi of `B'` that agrees with `X` on the covered standard Levi of
`I`. If `Z` is the irreducible socle of the normalized induction of `τ` and the normalized
Jacquet module of `Z` along `B` is irreducible, then that Jacquet module is equivalent to `T`. -/
theorem refinedSocle_jacquet_nonempty_equiv
    (B : BlockShape r) (S : BlockRefinement B) (B' : BlockShape r) {I : Finset (Fin (r - 1))}
    (hC₀ : kpRootShape r I = B.flatten S) (hB' : kpRootShape r I = B')
    (hIK : I ⊆ BlockShape.leviRootSubsetEquiv r B)
    (T : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hT : letI := D.topology; T.obj.IsIrreducible)
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage (B.flatten S) σ))
    (f₀ : letI := D.topology; T.obj ⟶ (refinedCoveredInductionFunctor.{u, u} B S σ D hn).obj X)
    (hf₀ : letI := D.topology; Function.Injective (SmoothRep.hom f₀))
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B')
    (eX : letI := D.topology; SmoothRep.pullback (kpShapeLeviEquiv σ D I hC₀) X ≅
      SmoothRep.pullback (kpShapeLeviEquiv σ D I hB') τ.obj)
    (Z : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hZ : letI := D.topology; IsIrreducibleSocle
      ((kpNormalizedInduction σ D hn ε B').obj τ).obj.representation Z.obj.representation)
    (hR : letI := D.topology; ((kpNormalizedJacquet σ D hn ε B).obj Z).obj.IsIrreducible) :
    letI := D.topology
    Nonempty (((kpNormalizedJacquet σ D hn ε B).obj Z).obj.representation.Equiv
      T.obj.representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let K' := BlockShape.leviRootSubsetEquiv r B
  have hB₀ : kpRootShape r K' = B := kpRootShape_leviRootSubsetEquiv r B
  let jB := kpShapeLeviEquiv σ D K' hB₀
  let eW := kpWholeLeviEquiv σ D
  let T' := SmoothRep.pullback jB T.obj
  let τ' := SmoothRep.pullback (kpShapeLeviEquiv σ D I hB') τ.obj
  let IndK := kpLeviInduction σ D hn hIK
  let IndKU := kpLeviInduction σ D hn (Finset.subset_univ K')
  let P := (kpLeviInduction σ D hn (Finset.subset_univ I)).obj τ'
  -- `T'` embeds in the relative induction of `τ'`
  let eRef := refinedCoveredInductionKPLeviIso σ D hn B S hIK hC₀ hB₀ X
  let f₁ : T' ⟶ IndK.obj τ' :=
    (SmoothRep.pullbackFunctor jB).map f₀ ≫ eRef.hom ≫ IndK.map eX.hom
  have hf₁ : Function.Injective (SmoothRep.hom f₁) :=
    ((SmoothRep.hom_hom_injective (IndK.mapIso eX)).comp
      (SmoothRep.hom_hom_injective eRef)).comp hf₀
  -- induction in stages
  obtain ⟨st⟩ := (kpLeviParabolicStages F r n σ D hn).2 I K' Finset.univ hIK
    (Finset.subset_univ K')
  let sI : IndKU.obj (IndK.obj τ') ≅ P := st.app τ'
  have hIndK := kpLeviInduction_mapsShortExactIntertwiners σ D hn (Finset.subset_univ K')
    ((kpLeviParabolicGeometry F r n σ D hn).2.2.1 K' Finset.univ (Finset.subset_univ K'))
  let i₁ : IndKU.obj T' ⟶ P := IndKU.map f₁ ≫ sI.hom
  have hi₁ : Function.Injective (SmoothRep.hom i₁) := by
    change Function.Injective (SmoothRep.hom (IndKU.map f₁ ≫ sI.hom))
    rw [SmoothRep.hom_comp]
    exact (SmoothRep.hom_hom_injective sI).comp
      (Derivative.LevelCalculus.map_injective_of_exact hIndK f₁ hf₁)
  -- finite length and nontriviality of the induction of `T'`
  have hT' : T'.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff _ jB).mpr hT
  have hfin : (IndKU.obj T').HasFiniteLength :=
    kpLeviInduction_univ_hasFiniteLength σ D hn K' T' hT'
  have hT'nt : Nontrivial T' := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hT'
  have hnt : Nontrivial (IndKU.obj T') := by
    let RK := kpLeviJacquet σ D hn (Finset.subset_univ K')
    have hR' : Nontrivial (RK.obj (IndKU.obj T')) := @Function.Surjective.nontrivial _ _ hT'nt _
      (kpLeviFirstAdjunction_counit_surjective σ D hn (Finset.subset_univ K') T')
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have := ExactFunctorIrreducibility.obj_subsingleton RK
      (kpLeviJacquet_isExact σ D hn (Finset.subset_univ K')) (IndKU.obj T')
    exact (not_nontrivial_iff_subsingleton.mpr this) hR'
  -- the socle on the root-subset side embeds in the induction of `T'`
  have hZ' : IsIrreducibleSocle P.representation (SmoothRep.pullback eW Z.obj).representation :=
    (hZ.comp_groupMulEquiv eW.toMulEquiv).of_equiv
      (SmoothRep.equivOfIso (kpNormalizedInductionShapeIso σ D hn ε I hB' τ))
  obtain ⟨jZ, hjZ⟩ := hZ'.finiteLengthSubobjectEmbedding hfin (SmoothRep.hom i₁) hi₁
  have hZnt : Nontrivial (SmoothRep.pullback eW Z.obj) :=
    Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hZ'.1
  have hjZ0 : jZ ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : SmoothRep.pullback eW Z.obj)
    have h1 : jZ v = 0 :=
      LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap h) v
    exact hv (hjZ (h1.trans (map_zero jZ).symm))
  -- identification of the Jacquet module
  let eJac := kpNormalizedJacquetShapeIso σ D hn ε K' hB₀ Z
  have hW : ((kpLeviJacquet σ D hn (Finset.subset_univ K')).obj
      (SmoothRep.pullback eW Z.obj)).IsIrreducible :=
    SmoothRep.isIrreducible_of_iso eJac ((isIrreducible_comp_continuousMulEquiv_iff _ jB).mpr hR)
  let eR := kpLeviJacquetEquivOfNonzero σ D hn (Finset.subset_univ K')
    (SmoothRep.pullback eW Z.obj) T' hW hT' jZ hjZ0
  exact ⟨equivOfCompMulEquiv jB.toMulEquiv ((SmoothRep.equivOfIso eJac).trans eR)⟩

end Detection

section Segment

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))

local notation "G" => fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- A metaplectic tensor product `X` over a block shape `C` of a family `α` gives a metaplectic
tensor product `X'` over an equal shape `C'` of the corresponding family `α'`, for any
comparison, such that the pullbacks of `X` and `X'` to the covered standard Levi of a root
subset `I` with root shape `C = C'` are isomorphic. -/
theorem exists_tensor_transport_of_heq {r : ℕ} (C C' : BlockShape r) (hCC : C = C')
    (I : Finset (Fin (r - 1))) (hI : kpRootShape r I = C) (hI' : kpRootShape r I = C')
    (m₀ : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun k => K (C.size k)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (C.leviEmbedding F))
    (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle C' (fun k => K (C'.size k)) H c) (G r)
      (MonoidHom.id (rootsOfUnity n F)) (C'.leviEmbedding F))
    (hC : 0 < C.length) (hC' : 0 < C'.length)
    (α : ∀ k : Fin C.length, KPFamilyRep K H c ε D (C.size k))
    (α' : ∀ k : Fin C'.length, KPFamilyRep K H c ε D (C'.size k)) (hα : HEq α α')
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (X : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε C)
    (hX : IsGenuineMetaplecticTensorProduct C n (G r) hn (D r) ε (fun k => K (C.size k)) H c m₀
      hA (fun k => D (C.size k)) hC α ω X) :
    ∃ X' : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε C',
      IsGenuineMetaplecticTensorProduct C' n (G r) hn (D r) ε (fun k => K (C'.size k)) H c m'
        hA (fun k => D (C'.size k)) hC' α' ω X' ∧
      letI := (D r).topology
      Nonempty (SmoothRep.pullback (kpShapeLeviEquiv (G r) (D r) I hI) X.obj ≅
        SmoothRep.pullback (kpShapeLeviEquiv (G r) (D r) I hI') X'.obj) := by
  subst hCC
  obtain rfl := eq_of_heq hα
  exact ⟨X, (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn) (hexp := hA)
    (hB := hC) (m := m₀) (m' := m') (π := α) (ω := ω) (τ := X)).mp hX, ⟨Iso.refl _⟩⟩

set_option maxHeartbeats 16000000 in
/-- Kaplan, Lapid and Zou, Proposition 7.2, the formula at a divisible cut, for a segment
`Θ = [a, b]_ρ` whose step is the reducibility exponent `s₀` of its irreducible quasicuspidal base
or `-s₀`, split as `[a, a + l₁ - 1]_ρ` and `[a + l₁, b]_ρ` (with starts `a₁ = a` and
`a₂ = a + l₁`): for representations `Z(Θ)_ω`, `Z([a, a + l₁ - 1]_ρ)` and `Z([a + l₁, b]_ρ)`, the
normalized Jacquet module of `Z(Θ)_ω` along `(l₁ r₀, l₂ r₀)` is a metaplectic tensor product of
the two smaller representations for `ω`, for every comparison `m`. Every block shape of positive
rank admits a comparison with identity cochain, `H` is skew with radical the `n`-th powers, and
the covers have the torus law. -/
theorem KPSegment.split_jacquet_tensor [NeZero n]
    (Θ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (l₁ l₂ : ℕ) (h₁ : 0 < l₁) (h₂ : 0 < l₂) (hl : l₁ + l₂ = Θ.length)
    (a₁ a₂ : ℤ) (ha₁ : a₁ = Θ.start) (ha₂ : a₂ = Θ.start + l₁)
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hbase : letI := (D Θ.rank).topology; Θ.base.obj.IsIrreducible)
    (hquasi : letI := (D Θ.rank).topology;
      IsKPQuasicuspidal (G Θ.rank) (D Θ.rank) hn Θ.base.obj.representation)
    (s₀ : ℝ) (hexpo : IsKPReducibilityExponent hn hA K H c D ε Θ.rank_pos Θ.base s₀)
    (hsign : Θ.exponent = s₀ ∨ Θ.exponent = -s₀)
    (ω : Subgroup.center (G Θ.degree).Extension →* ℂˣ)
    (Z : letI := (D Θ.degree).topology; GenuineSmoothRep.{u, u, u} (inl (G Θ.degree)) ε)
    (hZ : IsKPSegmentSocle hn hA K H c D ε Θ ω Z)
    (ω₁ : Subgroup.center (G (Θ.reposition a₁ l₁ h₁).degree).Extension →* ℂˣ)
    (ω₂ : Subgroup.center (G (Θ.reposition a₂ l₂ h₂).degree).Extension →* ℂˣ)
    (Z₁ : letI := (D (Θ.reposition a₁ l₁ h₁).degree).topology;
      GenuineSmoothRep.{u, u, u} (inl (G (Θ.reposition a₁ l₁ h₁).degree)) ε)
    (Z₂ : letI := (D (Θ.reposition a₂ l₂ h₂).degree).topology;
      GenuineSmoothRep.{u, u, u} (inl (G (Θ.reposition a₂ l₂ h₂).degree)) ε)
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε (Θ.reposition a₁ l₁ h₁) ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε (Θ.reposition a₂ l₂ h₂) ω₂ Z₂)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (Θ.splitShape l₁ l₂ h₁ h₂ hl)
        (fun i => K ((Θ.splitShape l₁ l₂ h₁ h₂ hl).size i)) H c)
      (G Θ.degree) (MonoidHom.id (rootsOfUnity n F))
      ((Θ.splitShape l₁ l₂ h₁ h₂ hl).leviEmbedding F)) :
    IsGenuineMetaplecticTensorProduct (Θ.splitShape l₁ l₂ h₁ h₂ hl) n (G Θ.degree) hn
      (D Θ.degree) ε (fun i => K ((Θ.splitShape l₁ l₂ h₁ h₂ hl).size i)) H c m hA
      (fun i => D ((Θ.splitShape l₁ l₂ h₁ h₂ hl).size i)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => letI := (D s).topology;
          GenuineSmoothRep.{u, u, u} (inl (G s)) ε)
        (Θ.reposition a₁ l₁ h₁).degree_pos (Θ.reposition a₂ l₂ h₂).degree_pos
        (Θ.split_degree_add l₁ l₂ hl) Z₁ Z₂)
      ω
      (letI := (D Θ.degree).topology;
        (kpNormalizedJacquet (G Θ.degree) (D Θ.degree) hn ε
          (Θ.splitShape l₁ l₂ h₁ h₂ hl)).obj Z) := by
  subst ha₁ ha₂
  let : TopologicalSpace (G Θ.degree).Extension := (D Θ.degree).topology
  -- comparisons with identity cochain
  have eB := hcmp Θ.degree_pos (Θ.splitShape l₁ l₂ h₁ h₂ hl)
  have e₀ := hcmp Θ.degree_pos
    ((Θ.splitShape l₁ l₂ h₁ h₂ hl).flatten (Θ.splitRefinement l₁ l₂ h₁ h₂ hl))
  have eᵢ := fun i => hcmp ((Θ.splitShape l₁ l₂ h₁ h₂ hl).positive i)
    (Θ.splitRefinement l₁ l₂ h₁ h₂ hl i)
  have hS : ∀ i, 0 < (Θ.splitRefinement l₁ l₂ h₁ h₂ hl i).length := by
    intro i
    obtain ⟨i, hi⟩ := i
    change i < 2 at hi
    interval_cases i
    · exact h₁
    · exact h₂
  have hC : 0 < ((Θ.splitShape l₁ l₂ h₁ h₂ hl).flatten
      (Θ.splitRefinement l₁ l₂ h₁ h₂ hl)).length := by
    rw [Θ.splitRefinement_flatten l₁ l₂ h₁ h₂ hl]
    exact Θ.length_pos
  -- the coarse tensor `T` of the two smaller representations
  have hirr₁ : letI := (D (Θ.reposition Θ.start l₁ h₁).degree).topology;
      Z₁.obj.IsIrreducible := hZ₁.choose_spec.choose_spec.2.1
  have hirr₂ : letI := (D (Θ.reposition (Θ.start + l₁) l₂ h₂).degree).topology;
      Z₂.obj.IsIrreducible := hZ₂.choose_spec.choose_spec.2.1
  have hπ := blockPairFamily_isIrreducible (Θ.reposition Θ.start l₁ h₁).degree_pos
    (Θ.reposition (Θ.start + l₁) l₂ h₂).degree_pos (Θ.split_degree_add l₁ l₂ hl) Z₁ Z₂
    hirr₁ hirr₂
  have compat := Θ.split_compatible l₁ l₂ h₁ h₂ hl hcmp hskew hrad htorus hbase eB.choose
    eB.choose_spec ω Z hZ ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂
  have eT := exists_isGenuineMetaplecticTensorProduct (Θ.splitShape l₁ l₂ h₁ h₂ hl) n
    (G Θ.degree) hn (D Θ.degree) ε (fun i => K ((Θ.splitShape l₁ l₂ h₁ h₂ hl).size i)) H c
    eB.choose hA (fun i => D ((Θ.splitShape l₁ l₂ h₁ h₂ hl).size i)) Nat.zero_lt_two
    (blockPairFamily (T := fun s => letI := (D s).topology;
        GenuineSmoothRep.{u, u, u} (inl (G s)) ε)
      (Θ.reposition Θ.start l₁ h₁).degree_pos (Θ.reposition (Θ.start + l₁) l₂ h₂).degree_pos
      (Θ.split_degree_add l₁ l₂ hl) Z₁ Z₂) hπ ω compat
  -- the inner tensors
  have hmap : ∀ s, 0 < s → ∀ C : BlockShape s, NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun i => K (C.size i)) H c) (G s) (MonoidHom.id _)
      (C.leviEmbedding F) := fun s hs C => (hcmp hs C).choose
  have hInner := Θ.exists_split_inner_tensor hn hA K H c ε D l₁ l₂ h₁ h₂ hl ω₁ ω₂ Z₁ Z₂
    (fun m' => (Θ.reposition Θ.start l₁ h₁).socle_fullWord hn hA K H c D ε hskew hrad htorus
      hmap hbase hquasi s₀ hexpo hsign ω₁ Z₁ hZ₁ m')
    (fun m' => (Θ.reposition (Θ.start + l₁) l₂ h₂).socle_fullWord hn hA K H c D ε hskew hrad
      htorus hmap hbase hquasi s₀ hexpo hsign ω₂ Z₂ hZ₂ m')
    (fun i => (eᵢ i).choose) hS
  -- the fine tensor `X` with `T` in its relative induction
  have emb := exists_refinedCoveredInduction_tensor_embedding (Θ.splitShape l₁ l₂ h₁ h₂ hl)
    (Θ.splitRefinement l₁ l₂ h₁ h₂ hl) K hn H c ε D eB.choose (fun i => (eᵢ i).choose)
    e₀.choose Nat.zero_lt_two hS hC
    (blockPairFamily (T := fun s => letI := (D s).topology;
        GenuineSmoothRep.{u, u, u} (inl (G s)) ε)
      (Θ.reposition Θ.start l₁ h₁).degree_pos (Θ.reposition (Θ.start + l₁) l₂ h₂).degree_pos
      (Θ.split_degree_add l₁ l₂ hl) Z₁ Z₂)
    eT.choose (Θ.splitFineFamily K H c ε D l₁ l₂ h₁ h₂ hl) eB.choose_spec
    (fun i => (eᵢ i).choose_spec) e₀.choose_spec ω hπ eT.choose_spec
    (fun i => (hInner i).choose) (fun i => (hInner i).choose_spec)
  -- the data of `Z(Θ)_ω`
  have hI' := kpRootShape_leviRootSubsetEquiv Θ.degree Θ.shape
  have hI := hI'.trans (Θ.splitRefinement_flatten l₁ l₂ h₁ h₂ hl).symm
  have hτ := hZ.choose_spec.choose_spec.1
  have hsoc := hZ.choose_spec.choose_spec.2
  -- transport of `X` to the uniform shape of `Θ` and comparison with the tensor of `Z(Θ)_ω`
  have etr := exists_tensor_transport_of_heq hn hA K H c ε D _ Θ.shape
    (Θ.splitRefinement_flatten l₁ l₂ h₁ h₂ hl) (BlockShape.leviRootSubsetEquiv Θ.degree Θ.shape)
    hI hI' e₀.choose hZ.choose hC Θ.length_pos (Θ.splitFineFamily K H c ε D l₁ l₂ h₁ h₂ hl)
    Θ.factors (Θ.heq_splitFineFamily K H c ε D l₁ l₂ h₁ h₂ hl) ω emb.choose
    emb.choose_spec.choose_spec.1
  have hirr : ∀ i : Fin Θ.shape.length, letI := (D (Θ.shape.size i)).topology;
      (Θ.factors i).obj.IsIrreducible := fun i => Θ.member_isIrreducible i hbase
  have eτ := nonempty_iso_of_isGenuineMetaplecticTensorProduct Θ.shape n (G Θ.degree) hn
    (D Θ.degree) ε (fun i => K (Θ.shape.size i)) H c hZ.choose hA (fun i => D (Θ.shape.size i))
    Θ.length_pos Θ.factors Θ.degree_pos (htorus _) (fun i => htorus _) hskew hrad hirr ω
    etr.choose hZ.choose_spec.choose etr.choose_spec.1 hτ
  have eX : SmoothRep.pullback (kpShapeLeviEquiv (G Θ.degree) (D Θ.degree)
        (BlockShape.leviRootSubsetEquiv Θ.degree Θ.shape) hI) emb.choose.obj ≅
      SmoothRep.pullback (kpShapeLeviEquiv (G Θ.degree) (D Θ.degree)
        (BlockShape.leviRootSubsetEquiv Θ.degree Θ.shape) hI') hZ.choose_spec.choose.obj :=
    etr.choose_spec.2.some ≪≫ (SmoothRep.pullbackFunctor _).mapIso
      ((ObjectProperty.ι _).mapIso eτ.some)
  -- irreducibility of the Jacquet module of `Z(Θ)_ω` at the split
  have hR := kpNormalizedJacquet_isIrreducible_at_coarsening (G Θ.degree) (D Θ.degree) hn ε
    kpLeviCuspidalGeometricLemma kpLeviParabolicStages Θ.shape (Θ.splitShape l₁ l₂ h₁ h₂ hl)
    (Θ.splitShape_cuts_subset l₁ l₂ h₁ h₂ hl) Θ.rank_pos (fun _ => rfl) hZ.choose_spec.choose Z
    (kpMetaplecticTensor_quasicuspidal (hτ := hτ)
      (hFactors := fun _ => IsKPQuasicuspidal.realPowerTwist (G Θ.rank) (D Θ.rank) hn _ hquasi _))
    (SmoothRep.IsSubrepresentation.isSubquotient
      ⟨SmoothRep.ofHom hsoc.2.choose, hsoc.2.choose_spec.1⟩)
    (Θ.socle_fullWord hn hA K H c D ε hskew hrad htorus hmap hbase hquasi s₀ hexpo hsign ω Z hZ
      hZ.choose).1
  -- detection
  have e := refinedSocle_jacquet_nonempty_equiv (G Θ.degree) (D Θ.degree) hn ε
    (Θ.splitShape l₁ l₂ h₁ h₂ hl) (Θ.splitRefinement l₁ l₂ h₁ h₂ hl) Θ.shape hI hI'
    (Θ.splitShape_roots_subset l₁ l₂ h₁ h₂ hl) eT.choose eT.choose_spec.1 emb.choose.obj
    emb.choose_spec.choose emb.choose_spec.choose_spec.2 hZ.choose_spec.choose eX Z hsoc hR
  exact (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn) (hexp := hA)
    (hB := Nat.zero_lt_two) (m := eB.choose) (m' := m) (D := D Θ.degree) (ε := ε)
    (Dᵢ := fun i => D ((Θ.splitShape l₁ l₂ h₁ h₂ hl).size i))
    (π := blockPairFamily (T := fun s => letI := (D s).topology;
        GenuineSmoothRep.{u, u, u} (inl (G s)) ε)
      (Θ.reposition Θ.start l₁ h₁).degree_pos (Θ.reposition (Θ.start + l₁) l₂ h₂).degree_pos
      (Θ.split_degree_add l₁ l₂ hl) Z₁ Z₂) (ω := ω)
    (τ := (kpNormalizedJacquet (G Θ.degree) (D Θ.degree) hn ε
      (Θ.splitShape l₁ l₂ h₁ h₂ hl)).obj Z)).mp
    (IsGenuineMetaplecticTensorProduct.of_iso
      (i := ObjectProperty.isoMk _ (SmoothRep.mkIso e.some.symm)) (h := eT.choose_spec))

end Segment

end Langlands.KazhdanPatterson
