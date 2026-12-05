import Langlands.Covering.KazhdanPatterson.KPProfileScalarNorms
import Langlands.Covering.KazhdanPatterson.KPUniformMaximalStrictSpectra

/-! # Strict maximal Jacquet spectra from the norms of Jacquet profile scalars -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar)
open GeneralLinear.Iwasawa (torus)
open ProductLeviChamber (fund)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction Langlands.Group.Center.centerCommGroup

universe u

section PrefixBlocks

/-- The first `j` blocks `{p | p < j}` among `m` blocks. -/
def kpUniformPrefixBlocks (m j : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun p : Fin m => p.val < j

@[simp]
theorem mem_kpUniformPrefixBlocks {m j : ℕ} (p : Fin m) :
    p ∈ kpUniformPrefixBlocks m j ↔ p.val < j := by
  simp [kpUniformPrefixBlocks]

end PrefixBlocks

section Matrix

variable {F : Type u} [Field F] {m d : ℕ} (hd : 0 < d)

/-- In the uniform shape, the coordinate of position `x` of block `p` is `p * d + x`. -/
private theorem uniform_indexEquiv_val (p : Fin (BlockShape.uniform m d hd).length)
    (x : Fin ((BlockShape.uniform m d hd).size p)) :
    ((BlockShape.uniform m d hd).indexEquiv ⟨p, x⟩).val = p.val * d + x.val := by
  simp only [BlockShape.indexEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply, Nat.add_right_cancel_iff]
  change ∑ _x : Fin p.val, d = _
  simp [mul_comm]

/-- A scalar in a single block is the block scalar of the corresponding single tuple. -/
private theorem leviEmbedding_scalar_eq_blockScalar {r : ℕ} (B : BlockShape r) (p : Fin B.length)
    (a : Fˣ) :
    B.leviEmbedding F (leviBlockInclusion B p (scalar a)) = B.blockScalar F (Pi.mulSingle p a) := by
  simp only [BlockShape.blockScalar, MonoidHom.comp_apply]
  apply congrArg (B.leviEmbedding F)
  funext q
  change (Pi.mulSingle p (scalar a) : B.Levi F) q = scalar ((Pi.mulSingle p a : Fin B.length → Fˣ) q)
  by_cases hq : q = p
  · subst q
    simp only [Pi.mulSingle_eq_same]
  · simp only [Pi.mulSingle_eq_of_ne hq, map_one]

/-- The block scalar equal to `a ^ k` on the first `j` blocks of the uniform shape and to `1` on
the others is the diagonal matrix with `a ^ k` in the first `j * d` coordinates. -/
private theorem uniform_blockScalar_prefix (j : ℕ) (a : Fˣ) (k : ℕ) :
    (BlockShape.uniform m d hd).blockScalar F
        (fun p : Fin (BlockShape.uniform m d hd).length => if p.val < j then a ^ k else 1) =
      torus a (k • fund (m * d) (j * d)) := by
  apply Units.ext
  rw [BlockShape.coe_blockScalar, GeneralLinear.Iwasawa.torus_val]
  congr 1
  funext y
  obtain ⟨⟨p, x⟩, rfl⟩ := (BlockShape.uniform m d hd).indexEquiv.surjective y
  rw [Equiv.symm_apply_apply]
  have hy := uniform_indexEquiv_val hd p x
  have hx : x.val < d := x.isLt
  have hiff : p.val < j ↔ p.val * d + x.val < j * d := by
    constructor
    · intro h
      have : (p.val + 1) * d ≤ j * d := Nat.mul_le_mul_right d h
      nlinarith
    · intro h
      by_contra hc
      have : j * d ≤ p.val * d := Nat.mul_le_mul_right d (not_lt.mp hc)
      omega
  simp only [Pi.smul_apply, fund, hy]
  by_cases hp : p.val < j
  · simp [hp, hiff.mp hp]
  · have hn : ¬p.val * d + x.val < j * d := fun h => hp (hiff.mpr h)
    simp [hp, hn]

end Matrix

section Projection

variable {F : Type u} [Field F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (κ : ∀ i : Fin (BlockShape.uniform m d hd).length,
    CentralTwoCocycle (GeneralLinear ((BlockShape.uniform m d hd).size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform m d hd) κ H c) σ
    (MonoidHom.id _) ((BlockShape.uniform m d hd).leviEmbedding F))

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

/-- The product of the central block scalars over a set `S` of blocks projects to the block
scalar of the product over `S` of the tuples equal to `a ^ n` in one block and to `1` in the
others. -/
theorem projection_kpUniformBlockScalarProduct (S : Finset (Fin m)) (a : Fˣ) :
    projection σ (((kpUniformBlockScalarProduct hd σ κ H c mB S a :
          Subgroup.center (kpStandardLevi σ I)) : kpStandardLevi σ I) : σ.Extension) =
      (B).blockScalar F (∏ p ∈ S, Pi.mulSingle (p : Fin (B).length) (a ^ n)) := by
  classical
  let φ : Subgroup.center (kpStandardLevi σ I) →* GeneralLinear (m * d) F :=
    (projection σ).comp ((kpStandardLevi σ I).subtype.comp (Subgroup.center _).subtype)
  have hfac : ∀ p : Fin m, φ (kpUniformBlockScalarCenter hd σ κ H c mB p a) =
      (B).blockScalar F (Pi.mulSingle (p : Fin (B).length) (a ^ n)) := fun p =>
    (projection_coveredLeviBlockScalarPower B σ κ H c mB n p a).trans
      (leviEmbedding_scalar_eq_blockScalar B p (a ^ n))
  change φ (∏ p ∈ S, kpUniformBlockScalarCenter hd σ κ H c mB p a) = _
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty, map_one]
  | insert p S hp ih => simp only [Finset.prod_insert hp, map_mul, ih, hfac]

/-- The product of the central block scalars of the first `j` blocks projects to the diagonal
matrix with `a ^ n` in the first `j * d` coordinates and `1` in the others. -/
theorem projection_kpUniformBlockScalarProduct_prefix (j : ℕ) (a : Fˣ) :
    projection σ (((kpUniformBlockScalarProduct hd σ κ H c mB (kpUniformPrefixBlocks m j) a :
          Subgroup.center (kpStandardLevi σ I)) : kpStandardLevi σ I) : σ.Extension) =
      torus a (n • fund (m * d) (j * d)) := by
  rw [projection_kpUniformBlockScalarProduct, ← uniform_blockScalar_prefix hd j a n]
  congr 1
  refine funext fun (q : Fin m) => ?_
  change (∏ p ∈ kpUniformPrefixBlocks m j, (Pi.mulSingle p (a ^ n) : Fin m → Fˣ)) q = _
  rw [Finset.prod_apply]
  by_cases hq : q.val < j
  · rw [ite_eq_left hq, Finset.prod_eq_single q]
    · exact Pi.mulSingle_eq_same q _
    · intro p _ hpq
      exact Pi.mulSingle_eq_of_ne (Ne.symm hpq) _
    · intro hq'
      exact absurd ((mem_kpUniformPrefixBlocks q).mpr hq) hq'
  · rw [ite_eq_right hq]
    refine Finset.prod_eq_one fun p hp => ?_
    have hp' : p.val < j := (mem_kpUniformPrefixBlocks p).mp hp
    have hpq : q ≠ p := fun h => hq (h ▸ hp')
    exact Pi.mulSingle_eq_of_ne hpq _

end Projection

section Spectra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (κ : ∀ i : Fin (BlockShape.uniform m d hd).length,
    CentralTwoCocycle (GeneralLinear ((BlockShape.uniform m d hd).size i) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (mB : NormalizedTwoCocycle.MapData (blockLeviCocycle (BlockShape.uniform m d hd) κ H c) σ
    (MonoidHom.id _) ((BlockShape.uniform m d hd).leviEmbedding F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B
local notation "ϖ" => LocalFieldData.uniformizerUnit (LocalFieldData.ofInstances F)

/-- At a maximal cut after `j` whole blocks, the test element has the projection of the product
of the central block scalars of the uniformizer over the first `j` blocks. -/
theorem projection_kpLeviPrefixUniformizerPower_maximal_eq_blockScalarProduct
    (i : Fin (m * d - 1)) (j : ℕ) (hij : i.val + 1 = j * d) :
    projection σ ((kpLeviPrefixUniformizerPower σ (kpMaximalJacquetShape (m * d) i) 1 :
        leviPreimage _ σ) : σ.Extension) =
      projection σ (((kpUniformBlockScalarProduct hd σ κ H c mB
        (kpUniformPrefixBlocks m j) (ϖ) :
          Subgroup.center (kpStandardLevi σ I)) : kpStandardLevi σ I) : σ.Extension) := by
  rw [projection_kpLeviPrefixUniformizerPower_maximal, projection_kpUniformBlockScalarProduct_prefix,
    hij]

set_option maxHeartbeats 800000 in
/-- **Strict maximal Jacquet spectra from profile norms.** Let `τ` be an irreducible
quasicuspidal genuine representation of the uniform covered Levi with `m` blocks of size `d`, on
which the `n`-th power of the lifted uniformizer in block `i` acts by the scalar `zf i`, and let
its transport `A` to the covered standard Levi have the regular central character `χ`. Let `π` be
a genuine subquotient of the normalized induction of `τ` whose pullback to the covered Levi of the
full root set embeds in the induction of `A`. Suppose that for every `0 < j < m` and every Jacquet profile
`e` of `π`, the product of the norms `‖zf (e p)‖` over the first `j` blocks `p` is below one.
Then `π` passes the strict maximal Jacquet spectral test. -/
theorem hasStrictKPMaximalJacquetSpectra_of_profileNorms
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hτq : letI := D.topology; IsKPLeviQuasicuspidal σ D hn B τ.obj.representation)
    (hτirr : letI := D.topology; τ.obj.IsIrreducible)
    (zf : Fin m → ℂ)
    (hzτ : letI := D.topology; ∀ (i : Fin m) (v : τ.obj),
      τ.obj.representation (coveredLeviBlockScalarPower B σ κ H c mB n i (ϖ)) v = zf i • v)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (w : Subgroup.center (kpStandardLevi σ I))
      (v : SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj),
      (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
        τ.obj).representation (w : kpStandardLevi σ I) v = (χ w : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (π : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (hπ : letI := D.topology
      SmoothRep.IsSubquotient π.obj ((kpNormalizedInduction σ D hn ε B).obj τ).obj)
    (ι : letI := D.topology
      SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj ⟶
        (kpLeviInduction σ D hn (Finset.subset_univ I)).obj
          (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
            τ.obj))
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι))
    (hnorm : letI := D.topology; ∀ j : ℕ, 0 < j → j < m → ∀ e : Equiv.Perm (Fin m),
      HasKPUniformProfile hd σ D hn
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I (kpRootShape_leviRootSubsetEquiv _ B))
          τ.obj)
        (SmoothRep.pullback (kpWholeLeviEquiv σ D) π.obj) e →
      ∏ p ∈ Finset.univ.filter (fun p : Fin m => p.val < j), ‖zf (e p)‖ < 1) :
    HasStrictKPMaximalJacquetSpectra σ D hn ε π := by
  let : TopologicalSpace σ.Extension := D.topology
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn Nat.cast_zero
  have hnt := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hτirr
  have hA :=
    isKPStandardCuspidal_of_shape σ D hn I (kpRootShape_leviRootSubsetEquiv _ B) τ.obj hτq
  refine hasStrictKPMaximalJacquetSpectra_of_uniformCentralAnnihilators hd σ D hn ε τ hτq π hπ ?_
  intro i hi z hz hproj
  obtain ⟨j, hj⟩ := hi
  have hij : i.val + 1 = j * d := by rw [hj, mul_comm]
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, zero_mul] at hij
      omega
    · exact h
  have hjm : j < m := by
    have hi' : i.val + 1 < m * d := by have := i.isLt; omega
    rw [hij] at hi'
    exact lt_of_mul_lt_mul_right hi' (Nat.zero_le d)
  let t : Subgroup.center (kpStandardLevi σ I) := ⟨z, hz⟩
  have ht : projection σ ((t : kpStandardLevi σ I) : σ.Extension) =
      projection σ (((kpUniformBlockScalarProduct hd σ κ H c mB
        (kpUniformPrefixBlocks m j) (ϖ) :
          Subgroup.center (kpStandardLevi σ I)) : kpStandardLevi σ I) : σ.Extension) :=
    hproj.trans
      (projection_kpLeviPrefixUniformizerPower_maximal_eq_blockScalarProduct hd σ κ H c mB i j hij)
  refine hasStrictAnnihilator_kpUniformJacquet_of_profiles _ hA χ hχ hreg ι hι t ?_
  intro e he
  rw [norm_kpUniformProfileScalar_of_projection_eq_prod hd σ κ H c mB D hn0 τ.obj hnt (ϖ) zf hzτ
    χ hχ e _ t ht]
  exact hnorm j hj0 hjm e he

end Spectra

end Langlands.KazhdanPatterson
