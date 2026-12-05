import Langlands.Covering.KazhdanPatterson.RefinedCoveredTensorQuotient
import Langlands.Covering.KazhdanPatterson.KPLeviBlockScalarConjugation
import Langlands.Covering.KazhdanPatterson.KPUniformWeylCosets
import Langlands.Covering.KazhdanPatterson.KPSegmentBlockScalar
import Langlands.Representation.Geometric.FlattenedLevi
import Langlands.GroupTheory.NilpotentPowerSection

/-! # Lifted block scalars in a refinement and their action on relative Jacquet modules -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (inl projection)

universe u

attribute [local instance] trivialCoefficientAction

section LiftValues

variable {F : Type u} [Field F] {A : Type u} [CommGroup A] {r : ℕ} (B : BlockShape r)
  (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ (MonoidHom.id A)
    (B.leviEmbedding F))

/-- The lift of a tuple supported in one block is the inclusion of that block. -/
theorem blockCoverLift_mulSingle (i : Fin B.length) (y : (twistedBlockCocycle B κ H c i).Extension) :
    blockCoverLift B κ H c σ mB (Pi.mulSingle i y) = coveredLeviBlockInclusion B σ κ H c mB i y := by
  apply Subtype.ext
  change mB.toMonoidHom (blockAssembly B κ H c (Pi.mulSingle i y)) =
    mB.toMonoidHom ⟨y.left, leviBlockInclusion B i y.right⟩
  congr 1
  apply NormalizedTwoCocycle.Extension.ext
  · change ∏ j, (Pi.mulSingle (M := fun j => (twistedBlockCocycle B κ H c j).Extension) i y j).left =
      y.left
    rw [Finset.prod_eq_single i]
    · rw [Pi.mulSingle_eq_same]
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj]
      rfl
    · intro h
      exact absurd (Finset.mem_univ i) h
  · funext j
    change (Pi.mulSingle (M := fun j => (twistedBlockCocycle B κ H c j).Extension) i y j).right =
      (Pi.mulSingle i y.right : B.Levi F) j
    by_cases hj : j = i
    · subst hj
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hj]
      rfl

/-- A lifted block scalar power is the power of the block inclusion of the lifted scalar. -/
theorem coveredLeviBlockScalarPower_val (e : ℕ) (i : Fin B.length) (a : Fˣ) :
    ((coveredLeviBlockScalarPower B σ κ H c mB e i a : leviPreimage B σ) : σ.Extension) =
      ((coveredLeviBlockInclusion B σ κ H c mB i ⟨1, Matrix.GeneralLinearGroup.scalar _ a⟩ :
        leviPreimage B σ) : σ.Extension) ^ e := by
  unfold coveredLeviBlockScalarPower coverScalarPower
  rw [map_pow, Subgroup.coe_pow]

end LiftValues

section FlattenScalars

variable {F : Type u} [Field F]

private theorem reindex_scalar {a b : ℕ} (h : a = b) (x : Fˣ) :
    GeneralLinear.reindex (finCongr h) (Matrix.GeneralLinearGroup.scalar (Fin a) x) =
      Matrix.GeneralLinearGroup.scalar (Fin b) x := by
  subst h
  ext i j
  simp [GeneralLinear.reindex]

/-- A scalar in one inner block, embedded through the coarse and inner Levis, is the scalar in the
corresponding block of the flattened shape. -/
theorem flatten_leviEmbedding_blockScalar {r : ℕ} (B : BlockShape r) (S : BlockRefinement B)
    (i : Fin B.length) (j : Fin (S i).length) (x : Fˣ) :
    B.leviEmbedding F (leviBlockInclusion B i ((S i).leviEmbedding F
        (leviBlockInclusion (S i) j (Matrix.GeneralLinearGroup.scalar _ x)))) =
      (B.flatten S).leviEmbedding F (leviBlockInclusion (B.flatten S) (B.flattenBlockEquiv S ⟨i, j⟩)
        (Matrix.GeneralLinearGroup.scalar _ x)) := by
  rw [← Geometric.flattenedLeviEquiv_embedding]
  congr 1
  funext i'
  change _ = (S i').leviEmbedding F (Geometric.flattenedLeviProductEquiv F B S
    (leviBlockInclusion (B.flatten S) (B.flattenBlockEquiv S ⟨i, j⟩)
      (Matrix.GeneralLinearGroup.scalar _ x)) i')
  by_cases hi : i' = i
  · subst hi
    simp only [leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    congr 1
    funext j'
    rw [Geometric.flattenedLeviProductEquiv_apply]
    by_cases hj : j' = j
    · subst hj
      simp only [Pi.mulSingle_eq_same]
      exact (reindex_scalar _ x).symm
    · have hne : B.flattenBlockEquiv S ⟨i', j'⟩ ≠ B.flattenBlockEquiv S ⟨i', j⟩ := by
        intro h
        apply hj
        have := (B.flattenBlockEquiv S).injective h
        simpa using this
      simp only [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hne, map_one]
  · simp only [leviBlockInclusion, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hi]
    symm
    convert (S i').leviEmbedding F |>.map_one
    funext j'
    rw [Geometric.flattenedLeviProductEquiv_apply]
    have hne : B.flattenBlockEquiv S ⟨i', j'⟩ ≠ B.flattenBlockEquiv S ⟨i, j⟩ := by
      intro h
      apply hi
      have := (B.flattenBlockEquiv S).injective h
      exact congrArg Sigma.fst this
    simp only [Pi.mulSingle_eq_of_ne hne, map_one]
    rfl

end FlattenScalars

section InnerScalar

variable {F : Type u} [Field F] {n r : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (B : BlockShape r) (S : BlockRefinement B)
  (mc : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData
    (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))

include hA in
/-- The lift to the coarse covered Levi of an inner lifted block scalar `n`-th power, placed in one
coarse block, is the lifted block scalar `n`-th power of the corresponding flattened block. Here
`n` kills the central kernel of the projection, so `n`-th powers of lifts depend only on the
projected matrix. -/
theorem blockCoverLift_mulSingle_innerScalar (i : Fin B.length) (j : Fin (S i).length) (a : Fˣ) :
    ((blockCoverLift B (fun i => K (B.size i)) H c ((K r).pointwiseMul (determinantTwist H c)) mc
        (Pi.mulSingle i ((coveredLeviBlockScalarPower (S i)
          ((K (B.size i)).pointwiseMul (determinantTwist H c)) (fun j => K ((S i).size j)) H c
          (mᵢ i) n j a : leviPreimage (S i) _) :
            ((K (B.size i)).pointwiseMul (determinantTwist H c)).Extension)) :
        leviPreimage B _) : ((K r).pointwiseMul (determinantTwist H c)).Extension) =
      ((coveredLeviBlockScalarPower (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))
        (fun k => K ((B.flatten S).size k)) H c m₀ n (B.flattenBlockEquiv S ⟨i, j⟩) a :
          leviPreimage (B.flatten S) _) : ((K r).pointwiseMul (determinantTwist H c)).Extension) := by
  rw [blockCoverLift_mulSingle, coveredLeviBlockScalarPower_val, coveredLeviBlockScalarPower_val,
    map_pow, Subgroup.coe_pow]
  apply pow_eq_of_map_eq_of_central_kernel n (projection ((K r).pointwiseMul (determinantTwist H c)))
    ((K r).pointwiseMul (determinantTwist H c)).ker_projection_le_center
    (((K r).pointwiseMul (determinantTwist H c)).ker_projection_pow n hA)
  exact flatten_leviEmbedding_blockScalar B S i j a

end InnerScalar

section Graded

/-- An element acting by a scalar on a representation acts by the same scalar on every graded
piece of a filtration. -/
theorem gradedRepresentation_apply_of_smul {k G : Type*} [Field k] [Group G] {A : Rep k G}
    {l : ℕ} (s : ObjectRepFiltration A l) (i : Fin l) (g : G) (c : k)
    (h : ∀ v, A.ρ g v = c • v) (v : s.gradedRepresentation i) :
    (s.gradedRepresentation i).ρ g v = c • v := by
  obtain ⟨y, rfl⟩ := s.gradedProjection_surjective i v
  have hy := Representation.IntertwiningMap.isIntertwining _ _ (s.gradedProjection i).hom g y
  rw [← hy]
  have hy' : (Rep.of (s.subrepresentation i.succ).toRepresentation).ρ g y = c • y :=
    Subtype.ext (h y.val)
  rw [hy', map_smul]

end Graded

section UniformConjugation

variable {F : Type u} [Field F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (κ : ∀ i : Fin (BlockShape.uniform m d hd).length,
    CentralTwoCocycle (GeneralLinear ((BlockShape.uniform m d hd).size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (mI : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform m d hd) κ H c) σ
    (MonoidHom.id _) ((BlockShape.uniform m d hd).leviEmbedding F))

/-- Conjugating a lifted block scalar `n`-th power by the inverse canonical lift of a block
permutation `e` gives the lifted block scalar `n`-th power of block `e j`. Here `n` kills the
central kernel of the projection (`hexp`); the statement concerns `n`-th powers only. -/
theorem kpUniformPermutationLift_inv_conj_blockScalarPower (hexp : ∀ z : rootsOfUnity n F, z ^ n = 1)
    (e : Equiv.Perm (Fin m)) (j : Fin m) (a : Fˣ) :
    (kpUniformPermutationLift hd σ e)⁻¹ *
        ((coveredLeviBlockScalarPower (BlockShape.uniform m d hd) σ κ H c mI n j a :
          leviPreimage _ σ) : σ.Extension) * kpUniformPermutationLift hd σ e =
      ((coveredLeviBlockScalarPower (BlockShape.uniform m d hd) σ κ H c mI n (e j) a :
        leviPreimage _ σ) : σ.Extension) := by
  have hw := CuspidalSupport.conjugatesLevi_blockPermutation (F := F) (BlockShape.uniform m d hd) e
  have hmap : CuspidalSupport.blockMap (BlockShape.uniform m d hd) (BlockShape.uniform m d hd)
      ((BlockShape.uniform m d hd).blockPermutation e) (e j) = j := by
    change Geometric.blockIndex (BlockShape.uniform m d hd)
      ((BlockShape.uniform m d hd).blockPermutation e
        ((BlockShape.uniform m d hd).index (e j) ⟨0, hd⟩)) = j
    have h1 := CuspidalSupport.blockIndex_blockPermutation (BlockShape.uniform m d hd) e
      ((BlockShape.uniform m d hd).index (e j) ⟨0, hd⟩)
    have h2 : Geometric.blockIndex (BlockShape.uniform m d hd)
        ((BlockShape.uniform m d hd).index (e j) ⟨0, hd⟩) = e j :=
      Geometric.blockIndex_index _ _ _
    exact h1.trans ((congrArg e.symm h2).trans (e.symm_apply_apply j))
  have h := coveredLeviBlockScalarPower_conj (BlockShape.uniform m d hd) σ κ H c mI n hexp
    (kpUniformPermutationLift hd σ e) (e j) j a (by
      rw [projection_kpUniformPermutationLift]
      have := permutation_conj_blockScalar (BlockShape.uniform m d hd) hw (e j) a
      rw [hmap] at this
      exact this)
  rw [← h]
  group

end UniformConjugation

section ExternalScalar

/-- An external tensor of actions that are the identity except in one factor, where the action is
a scalar, is that scalar. -/
theorem external_apply_eq_smul_of_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ι → Type*} [∀ i, Group (G i)] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] (ρ : ∀ i, Representation ℂ (G i) (V i)) (g : ∀ i, G i) (i₀ : ι) (c : ℂ)
    (h₀ : ∀ v, ρ i₀ (g i₀) v = c • v) (h₁ : ∀ i, i ≠ i₀ → ∀ v, ρ i (g i) v = v)
    (t : PiTensorProduct ℂ V) :
    FiniteTensor.external ρ g t = c • t := by
  have hlin : FiniteTensor.external ρ g = c • LinearMap.id := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change FiniteTensor.external ρ g (PiTensorProduct.tprod ℂ v) = c • PiTensorProduct.tprod ℂ v
    rw [FiniteTensor.external_tprod]
    have hv : (fun i => ρ i (g i) (v i)) = Function.update v i₀ (c • v i₀) := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        rw [Function.update_self, h₀]
      · rw [Function.update_of_ne hi, h₁ i hi]
    rw [hv, MultilinearMap.map_update_smul, Function.update_eq_self]
  rw [hlin]
  rfl

end ExternalScalar

section InnerScalarAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B.leviEmbedding F))
  (mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
    ((K (B.size i)).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((S i).leviEmbedding F))
  (m₀ : NormalizedTwoCocycle.MapData
    (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
    ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) ((B.flatten S).leviEmbedding F))
  (hB : 0 < B.length) (hS : ∀ i, 0 < (S i).length)
  (π : ∀ i : Fin B.length, KPFamilyRep K H c ε D (B.size i))
  (τ : letI := (D r).topology
    GenuineSmoothRep.{u, u, u}
      (leviPreimageCoefficientInclusion B ((K r).pointwiseMul (determinantTwist H c))) ε)
  (α : ∀ k : Fin (B.flatten S).length, KPFamilyRep K H c ε D ((B.flatten S).size k))

set_option maxHeartbeats 4000000 in
include hA in
/-- **Inner block scalars on the relative Jacquet module.** Let `τ` be a coarse metaplectic tensor
product whose block factor `π i₀` has, along `S i₀`, a normalized Jacquet module that is a
metaplectic tensor product of the nested fine factors. If the `n`-th power of a lifted scalar acts
by `a₀` on the fine factor in inner block `j₀`, then the lifted block scalar `n`-th power of the
corresponding flattened block acts by `a₀` on the whole refined relative Jacquet module of `τ`.
Here `n` kills the central kernel of the projection. -/
theorem refinedCoveredFineJacquet_innerScalar_apply
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hτ : IsGenuineMetaplecticTensorProduct B n ((K r).pointwiseMul (determinantTwist H c)) hn
      (D r) ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ)
    (i₀ : Fin B.length)
    (ω₀ : Subgroup.center ((K (B.size i₀)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (hInner : IsGenuineMetaplecticTensorProduct (S i₀) n
      ((K (B.size i₀)).pointwiseMul (determinantTwist H c)) hn (D (B.size i₀)) ε
      (fun j => K ((S i₀).size j)) H c (mᵢ i₀) hA (fun j => D ((S i₀).size j)) (hS i₀)
      (nestedRankRep B S K H c ε D α i₀) ω₀
      ((kpNormalizedJacquet ((K (B.size i₀)).pointwiseMul (determinantTwist H c))
        (D (B.size i₀)) hn ε (S i₀)).obj (π i₀)))
    (j₀ : Fin (S i₀).length) (a : Fˣ) (a₀ : ℂ)
    (ha₀ : letI := (D ((S i₀).size j₀)).topology;
      ∀ v : (nestedRankRep B S K H c ε D α i₀ j₀).obj,
        (nestedRankRep B S K H c ε D α i₀ j₀).obj.representation
          (coverScalarPower ((K ((S i₀).size j₀)).pointwiseMul (determinantTwist H c)) n a) v =
            a₀ • v) :
    letI : TopologicalSpace ((K r).pointwiseMul (determinantTwist H c)).Extension :=
      (D r).topology
    ∀ v : (refinedCoveredFineJacquetFunctor B S ((K r).pointwiseMul (determinantTwist H c))
        (D r) hn).obj τ.obj,
      ((refinedCoveredFineJacquetFunctor B S ((K r).pointwiseMul (determinantTwist H c))
          (D r) hn).obj τ.obj).representation
        (coveredLeviBlockScalarPower (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))
          (fun k => K ((B.flatten S).size k)) H c m₀ n (B.flattenBlockEquiv S ⟨i₀, j₀⟩) a) v =
        a₀ • v := by
  let : TopologicalSpace ((K r).pointwiseMul (determinantTwist H c)).Extension := (D r).topology
  let : ∀ i, TopologicalSpace ((K (B.size i)).pointwiseMul (determinantTwist H c)).Extension :=
    fun i => (D (B.size i)).topology
  obtain ⟨hτirr, -, f₀, v₀, hv₀⟩ := hτ
  let y := coveredLeviBlockScalarPower (S i₀) ((K (B.size i₀)).pointwiseMul (determinantTwist H c))
    (fun j => K ((S i₀).size j)) H c (mᵢ i₀) n j₀ a
  have hyM : (Pi.mulSingle i₀ y.val : ∀ i, ((K (B.size i)).pointwiseMul
      (determinantTwist H c)).Extension) ∈ Subgroup.pi Set.univ
        (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c))) := by
    intro i _
    by_cases hi : i = i₀
    · subst hi
      rw [Pi.mulSingle_eq_same]
      exact y.property
    · rw [Pi.mulSingle_eq_of_ne hi]
      exact Subgroup.one_mem _
  have hyQ : (Pi.mulSingle i₀ y.val : ∀ i, ((K (B.size i)).pointwiseMul
      (determinantTwist H c)).Extension) ∈
        blockCoverPowerSubgroup B n (fun i => K (B.size i)) H c := by
    rw [mem_blockCoverPowerSubgroup_iff]
    intro i
    by_cases hi : i = i₀
    · subst hi
      rw [Pi.mulSingle_eq_same]
      change projection _ y.val ∈ determinantPowerSubgroup n (B.size i) F
      rw [mem_determinantPowerSubgroup]
      have hyv := coveredLeviBlockScalarPower_val (S i)
        ((K (B.size i)).pointwiseMul (determinantTwist H c)) (fun j => K ((S i).size j)) H c
        (mᵢ i) n j₀ a
      refine ⟨GeneralLinear.determinant (projection _ ((coveredLeviBlockInclusion (S i)
        ((K (B.size i)).pointwiseMul (determinantTwist H c)) (fun j => K ((S i).size j)) H c
        (mᵢ i) j₀ ⟨1, Matrix.GeneralLinearGroup.scalar _ a⟩ : leviPreimage _ _) :
          ((K (B.size i)).pointwiseMul (determinantTwist H c)).Extension)), ?_⟩
      change _ = GeneralLinear.determinant (projection _ (y : ((K (B.size i)).pointwiseMul
        (determinantTwist H c)).Extension))
      rw [hyv, map_pow, map_pow]
    · rw [Pi.mulSingle_eq_of_ne hi]
      exact Subgroup.one_mem _
  let x : (blockCoverPowerSubgroup B n (fun i => K (B.size i)) H c).subgroupOf
      (Subgroup.pi Set.univ
        (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)))) :=
    ⟨⟨_, hyM⟩, hyQ⟩
  have hval : (refinedPowerToFineLevi B S ((K r).pointwiseMul (determinantTwist H c))
      (fun i => K (B.size i)) H c m hB x).val.val =
      (coveredLeviBlockScalarPower (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))
        (fun k => K ((B.flatten S).size k)) H c m₀ n (B.flattenBlockEquiv S ⟨i₀, j₀⟩) a).val :=
    blockCoverLift_mulSingle_innerScalar K H c hA B S m mᵢ m₀ i₀ j₀ a
  have hx : refinedPowerToFineLevi B S ((K r).pointwiseMul (determinantTwist H c))
      (fun i => K (B.size i)) H c m hB x ∈ Subgroup.center ((leviPreimage (B.flatten S)
        ((K r).pointwiseMul (determinantTwist H c))).subgroupOf
          (leviPreimage B ((K r).pointwiseMul (determinantTwist H c)))) := by
    rw [Subgroup.mem_center_iff]
    intro l
    apply Subtype.ext
    apply Subtype.ext
    change l.val.val * _ = _ * l.val.val
    rw [hval]
    have hc := coveredLeviBlockScalarPower_mem_center (B.flatten S)
      ((K r).pointwiseMul (determinantTwist H c)) (fun k => K ((B.flatten S).size k)) H c m₀ n hA
      (B.flattenBlockEquiv S ⟨i₀, j₀⟩) a
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hc ⟨_, l.property⟩)
  have hinner : ∀ w, (Jacquet.characterTwistedAction (π i₀).obj.representation
      (blockRadicalSection n hn hA (S i₀)
        ((K (B.size i₀)).pointwiseMul (determinantTwist H c))).val.range
      (leviPreimage (S i₀) ((K (B.size i₀)).pointwiseMul (determinantTwist H c)))
      (innerLevi_le_normalizer B S hn (fun i => K (B.size i)) H c (fun i => D (B.size i)) i₀)
      (kpBlockJacquetCharacter (S i₀) ((K (B.size i₀)).pointwiseMul (determinantTwist H c))
        (D (B.size i₀)) hn)) y w = a₀ • w := by
    intro w
    let g := kpNormalizedJacquetCoinvariantEquiv (S i₀)
      ((K (B.size i₀)).pointwiseMul (determinantTwist H c)) (D (B.size i₀)) hn ε (π i₀)
    have hr := hInner.blockScalarPower_action (S i₀) n
      ((K (B.size i₀)).pointwiseMul (determinantTwist H c)) hn (D (B.size i₀)) ε
      (fun j => K ((S i₀).size j)) H c (mᵢ i₀) hA (fun j => D ((S i₀).size j)) (hS i₀) j₀ a a₀ ha₀
    obtain ⟨u, rfl⟩ := g.toLinearEquiv.surjective w
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ g.toIntertwiningMap y u
    have h2 := congrArg g.toLinearEquiv (hr u)
    exact h1.symm.trans (h2.trans (map_smul g.toLinearEquiv a₀ u))
  have ha : ∀ w, Jacquet.characterTwistedAction
      (FiniteTensor.external (fun i => (π i).obj.representation))
      (blockCoverRefinedRadical B S n hn hA (fun i => K (B.size i)) H c)
      (Subgroup.pi Set.univ
        (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c))))
      (FiniteTensor.productSubgroup_le_normalizer
        (fun i => (blockRadicalSection n hn hA (S i)
          ((K (B.size i)).pointwiseMul (determinantTwist H c))).val.range)
        (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)))
        (innerLevi_le_normalizer B S hn (fun i => K (B.size i)) H c (fun i => D (B.size i))))
      (FiniteTensor.productCharacter
        (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)))
        (fun i => kpBlockJacquetCharacter (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c))
          (D (B.size i)) hn)) x.val w = a₀ • w := by
    intro w
    let e := FiniteTensor.productJacquetActionEquiv (fun i => (π i).obj.representation)
      (fun i => (blockRadicalSection n hn hA (S i)
        ((K (B.size i)).pointwiseMul (determinantTwist H c))).val.range)
      (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)))
      (innerLevi_le_normalizer B S hn (fun i => K (B.size i)) H c (fun i => D (B.size i)))
      (fun i => kpBlockJacquetCharacter (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)) hn)
    apply e.toLinearEquiv.injective
    have h1 := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap x.val w
    refine Eq.trans h1 (Eq.trans ?_ (map_smul e.toLinearEquiv a₀ w).symm)
    refine external_apply_eq_smul_of_single _ _ i₀ a₀ ?_ ?_ _
    · have hc : FiniteTensor.productSubgroupCoordinates
          (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)))
          x.val i₀ = y := Subtype.ext (Pi.mulSingle_eq_same _ _)
      intro v
      rw [hc]
      exact hinner v
    · intro i hi v
      have hc : FiniteTensor.productSubgroupCoordinates
          (fun i => leviPreimage (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c)))
          x.val i = 1 := Subtype.ext (Pi.mulSingle_eq_of_ne hi _)
      rw [hc, map_one]
      rfl
  have hJ := relativeJacquet_smul_of_productJacquet_smul B S
    ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε (fun i => K (B.size i)) H c m
    (fun i => D (B.size i)) hB π τ f₀
    (refinedCoveredDecomposition B S ((K r).pointwiseMul (determinantTwist H c)) (D r) hn).levi_le_normalizer
    (refinedCoveredJacquetCharacter B S ((K r).pointwiseMul (determinantTwist H c)) (D r) hn)
    (fun i => kpBlockJacquetCharacter (S i) ((K (B.size i)).pointwiseMul (determinantTwist H c))
      (D (B.size i)) hn)
    (fun w => refinedCoveredInverseHalfCharacter_blockCoverLift B S
      ((K r).pointwiseMul (determinantTwist H c)) (D r) hn (fun i => K (B.size i)) H c m
      (fun i => D (B.size i)) hB w.val.val (fun i => w.val.property i (Set.mem_univ _)))
    hτirr ⟨v₀, hv₀⟩ x hx a₀ ha
  intro v
  let Φ := refinedCoveredJacquetCoinvariantEquiv B S ((K r).pointwiseMul (determinantTwist H c))
    (D r) hn τ.obj
  have hz : (Aubert.General.subgroupOfContinuousEquiv (leviPreimage_flatten_le B S
      ((K r).pointwiseMul (determinantTwist H c)))).symm
        (coveredLeviBlockScalarPower (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))
          (fun k => K ((B.flatten S).size k)) H c m₀ n (B.flattenBlockEquiv S ⟨i₀, j₀⟩) a) =
      refinedPowerToFineLevi B S ((K r).pointwiseMul (determinantTwist H c))
        (fun i => K (B.size i)) H c m hB x :=
    Subtype.ext (Subtype.ext hval.symm)
  change ((refinedCoveredJacquetFunctor B S ((K r).pointwiseMul (determinantTwist H c)) (D r)
    hn).obj τ.obj).representation ((Aubert.General.subgroupOfContinuousEquiv
      (leviPreimage_flatten_le B S ((K r).pointwiseMul (determinantTwist H c)))).symm
        (coveredLeviBlockScalarPower (B.flatten S) ((K r).pointwiseMul (determinantTwist H c))
          (fun k => K ((B.flatten S).size k)) H c m₀ n (B.flattenBlockEquiv S ⟨i₀, j₀⟩) a)) v = _
  rw [hz]
  apply Φ.toLinearEquiv.injective
  have h2 := Representation.IntertwiningMap.isIntertwining _ _ Φ.toIntertwiningMap
    (refinedPowerToFineLevi B S ((K r).pointwiseMul (determinantTwist H c))
      (fun i => K (B.size i)) H c m hB x) v
  refine Eq.trans h2 (Eq.trans ?_ (map_smul Φ.toLinearEquiv a₀ v).symm)
  exact hJ _

end InnerScalarAction

section ShapeTransport

variable {F : Type u} [Field F] {n r : ℕ}
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

include hA in
/-- Lifted block scalar `n`-th powers of equal shapes in blocks with the same index have the same
value, whatever the comparisons. Here `n` kills the central kernel of the projection (`hA`), so
`n`-th powers of lifts depend only on the projected matrix. -/
theorem coveredLeviBlockScalarPower_val_eq_of_eq (C B' : BlockShape r) (hC : C = B')
    (m₀ : NormalizedTwoCocycle.MapData (blockLeviCocycle C (fun k => K (C.size k)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (C.leviEmbedding F))
    (m₁ : NormalizedTwoCocycle.MapData (blockLeviCocycle B' (fun k => K (B'.size k)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id _) (B'.leviEmbedding F))
    (i : Fin C.length) (j : Fin B'.length) (hij : i.val = j.val) (a : Fˣ) :
    (coveredLeviBlockScalarPower C ((K r).pointwiseMul (determinantTwist H c))
        (fun k => K (C.size k)) H c m₀ n i a).val =
      (coveredLeviBlockScalarPower B' ((K r).pointwiseMul (determinantTwist H c))
        (fun k => K (B'.size k)) H c m₁ n j a).val := by
  subst hC
  obtain rfl : i = j := Fin.ext hij
  rw [coveredLeviBlockScalarPower_val, coveredLeviBlockScalarPower_val]
  apply pow_eq_of_map_eq_of_central_kernel n (projection ((K r).pointwiseMul (determinantTwist H c)))
    ((K r).pointwiseMul (determinantTwist H c)).ker_projection_le_center
    (((K r).pointwiseMul (determinantTwist H c)).ker_projection_pow n hA)
  rfl

end ShapeTransport

end Langlands.KazhdanPatterson
