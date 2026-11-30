import Langlands.GroupScheme.Rational.SemistandardWeylTransporters
import Langlands.GroupScheme.Rational.MaximalSplitTorusConjugacyProof
import Langlands.GroupScheme.Rational.MaximalSplitTorusSubgroup
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Rationally conjugate semistandard Levis are conjugate by a relative Weyl element

If `Int(g)` carries a semistandard Levi `M` onto a semistandard Levi `M'`, the
maximal split torus `i` and its conjugate `i ≫ Int(g)` both lie in `M'`. Conjugacy of
maximal split tori in a connected reductive closed representative of `M'`
(Borel, *Linear Algebraic Groups*, Theorem 20.9(ii)) gives `m ∈ M'(k)` such that
`m * g` normalizes `i`; since `Int(m)` preserves `M'`, the class of `m * g` in the
relative Weyl group carries `M` onto `M'`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

/-- If `M = M'.comap Int(g)` and the torus `i` lies in `M`, the conjugate torus
`i ≫ Int(g)` lies in `M'`, on every test scheme. -/
theorem range_comp_innerIso_le_of_eq_comap {i : T.toGrp ⟶ G}
    {M M' : SubgroupFunctor G} (hi : SubgroupFunctor.range i ≤ M)
    (g : rationalPoints G) (hg : M = M'.comap (G.innerIso g).hom) :
    SubgroupFunctor.range (i ≫ (G.innerIso g).hom) ≤ M' := by
  intro X x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  have hy : y ≫ i.hom.hom ∈ M.carrier X := hi X (SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩)
  rw [hg, SubgroupFunctor.mem_comap] at hy
  rw [Grp.comp_hom_hom, ← Category.assoc]
  exact hy

/-- Let `jK : K ⟶ G` be a closed subgroup with `K` connected reductive, `i` a maximal
split torus of `G` factoring through `jK` as `iK`, and `s` a factorization through `jK`
of the conjugate torus `i ≫ Int(g)`. Then some `m ∈ K(k)` makes `jK(m) * g` a
normalizer point of `i`. -/
theorem exists_mul_mem_normalizerPoints_of_closedSubgroup
    {K : GroupScheme (Spec (CommRingCat.of k))} (hK : IsConnectedReductive K)
    (jK : K ⟶ G) (hjK : IsClosedSubgroup jK) (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
    (iK : T.toGrp ⟶ K) (hiK : iK ≫ jK = i) (s : T.toGrp ⟶ K) (g : rationalPoints G)
    (hs : s ≫ jK = i ≫ (G.innerIso g).hom) :
    ∃ m : rationalPoints K, (m ≫ jK.hom.hom) * g ∈ normalizerPoints i := by
  have hiK' : IsMaximalSplitTorus iK := by
    apply IsMaximalSplitTorus.of_comp hjK
    rw [hiK]
    exact hi
  have hs' : IsMaximalSplitTorus s := by
    apply IsMaximalSplitTorus.of_comp hjK
    rw [hs]
    exact hi.comp_iso (G.innerIso g)
  obtain ⟨m, e, hme⟩ := (maximalSplitTorusConjugacy k K hK).1 T T s iK hs' hiK'
  let σ : T ≅ T :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  have hn : IsNormalizingPoint i ((m ≫ jK.hom.hom) * g) σ := by
    change i ≫ (G.innerIso ((m ≫ jK.hom.hom) * g)).hom = e.hom ≫ i
    calc
      _ = (s ≫ jK) ≫ (G.innerIso (m ≫ jK.hom.hom)).hom := by
        rw [innerIso_mul_hom, hs, Category.assoc]
      _ = (s ≫ (K.innerIso m).hom) ≫ jK := by
        rw [Category.assoc, ← innerIso_hom_comp, Category.assoc]
      _ = e.hom ≫ i := by
        rw [hme, Category.assoc, hiK]
  exact ⟨m, (mem_normalizerPoints i).mpr ⟨σ, hn⟩⟩

/-- Rationally conjugate semistandard Levis are conjugate by a relative Weyl element:
the equality-transporter quotient `W(M'|G|M)` is nonempty. -/
theorem semistandardWeylConjugacyCoverage :
    SemistandardWeylConjugacyCoverageStatement.{u} := by
  intro k _ G hG T i hi M M' hM hconj
  obtain ⟨g, hg⟩ := hconj
  obtain ⟨p, hp⟩ := M.property
  obtain ⟨p', hp'⟩ := M'.property
  have hiM : SubgroupFunctor.range i ≤ M.val := p.torus_le_levi.trans_eq hp
  have hiM' : SubgroupFunctor.range i ≤ M'.val := p'.torus_le_levi.trans_eq hp'
  obtain ⟨H, K, R, j, l, r, -, hj, hl, hK, hlj, -, -, -⟩ := p'.isParabolicWithLeviAndRadical
  have hc : IsClosedSubgroup (l ≫ j) := hl.comp hj.isClosedSubgroup
  have hrep : M'.val.IsRepresentedBy (l ≫ j) :=
    ⟨IsClosedSubgroup.mono_overHom hc, hlj.trans hp'⟩
  obtain ⟨iK, -, hiK⟩ := hi.exists_lift hrep hc hiM'
  obtain ⟨s, -, hs⟩ := (hi.comp_iso (G.innerIso g)).exists_lift hrep hc
    (range_comp_innerIso_le_of_eq_comap hiM g hg)
  obtain ⟨m, hn⟩ :=
    exists_mul_mem_normalizerPoints_of_closedSubgroup hK (l ≫ j) hc i hi iK hiK s g hs
  have hm : m ≫ (l ≫ j).hom.hom ∈ M'.val.rationalPoints := by
    rw [← hrep.2]
    exact SubgroupFunctor.mem_range.mpr ⟨m, rfl⟩
  have hg' : M.val.comap (G.innerIso g).inv = M'.val :=
    (SubgroupFunctor.eq_comap_iso_iff (G.innerIso g)).mp hg
  refine ⟨Quotient.mk _ ⟨_,
    (mk_mem_semistandardWeylConjugacySet_iff i M M' hM ⟨_, hn⟩).mpr ?_⟩⟩
  change M.val.comap (G.innerIso ((m ≫ (l ≫ j).hom.hom) * g)).inv = M'.val
  rw [← innerIso_inv_hom, mul_inv_rev, innerIso_mul_hom, SubgroupFunctor.comap_comp,
    innerIso_inv_hom, innerIso_inv_hom, hg', ← innerIso_inv_hom]
  exact M'.val.comap_innerIso_hom_eq_of_mem (M'.val.rationalPoints.inv_mem hm)

end Langlands.GroupScheme
