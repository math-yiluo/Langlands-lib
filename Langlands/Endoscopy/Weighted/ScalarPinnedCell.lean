import Langlands.Endoscopy.Weighted.RationalPinnedProof
import Langlands.Endoscopy.Weighted.ScalarRepresentatives

/-! # Comparing pinned representatives by their simple root vectors -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.Endoscopy.Nonstandard Langlands.GroupScheme.Lie
open Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted
open scoped RationalLie GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

namespace PinnedOrbit

variable {k l : Type u} [Field k] [Field l] {G : GroupScheme (Spec (CommRingCat.of k))}
  {H : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {p : SplitPinning G} {q : SplitPinning H} {c : p.base.support → ℤ} {d : q.base.support → ℤ}
  (r : KostantRootMaps p c) (s : KostantRootMaps q d)

local instance {k : Type u} [Field k] : IsAffineHom (Ga k).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

private theorem linked_double (a : p.base.support) :
    ⁅⁅p.pinning.rootVector a, targetMapLinear (r.neg a) k (gaEpsilon k)⁆,
      p.pinning.rootVector a⁆ = c a • (p.pinning.rootVector a + p.pinning.rootVector a) := by
  rw [RationalPinned.negative_bracket, smul_lie, coroot_bracket a (p.pinning.rootVector_mem a),
    two_smul, Int.cast_smul_eq_zsmul]

/-- The double bracket with the pinned vector identifies the linked tangent
without a choice of coordinates on the Cartan subalgebra. -/
theorem linked_of_double (hw : IsUnit (Nat.card p.rootDatum.weylGroup : k))
    (hc : ∀ a, IsUnit (c a : k)) (a : p.base.support) {y : Additive (lieKernel G k)}
    (hy : y ∈ weightSpace p.inclusion (-p.rootDatum.root a))
    (he : ⁅⁅p.pinning.rootVector a, y⁆, p.pinning.rootVector a⁆ =
      c a • (p.pinning.rootVector a + p.pinning.rootVector a)) :
    y = targetMapLinear (r.neg a) k (gaEpsilon k) := by
  let e := p.pinning.rootVector a
  have hn : c a • (e + e) ≠ 0 := by
    rw [← Int.cast_smul_eq_zsmul k, ← two_smul k]
    intro hz
    have hz' : (2 : k) • e = 0 := by
      rw [← inv_smul_smul₀ (hc a).ne_zero ((2 : k) • e), hz, smul_zero]
    apply p.pinning.rootVector_ne_zero a
    change e = 0
    rw [← inv_smul_smul₀ (two_ne_zero hw a) e, hz', smul_zero]
  have hy₀ : y ≠ 0 := fun h => hn (he.symm.trans (by rw [h, lie_zero, zero_lie]))
  let W := weightSpace p.inclusion (-p.rootDatum.root a)
  have hdim : Module.finrank k W = 1 := by
    let := p.rootDatum.indexNeg
    have hn' : p.rootDatum.root (-a.val) = -p.rootDatum.root a := by simp
    unfold W
    rw [← hn']
    exact finrank_pinnedRootWeightSpace p (-a.val)
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' (⟨y, hy⟩ : W)
    (fun h => hy₀ (congrArg Subtype.val h))).mp hdim
      ⟨_, LinkedRoots.tangent_mem (r.neg_weight a)⟩
  have ht' : t • y = targetMapLinear (r.neg a) k (gaEpsilon k) := congrArg Subtype.val ht
  have ht1 : t = 1 := by
    apply smul_left_injective k hn
    dsimp only
    unfold e
    rw [one_smul, ← he, ← smul_lie, ← lie_smul, ht', linked_double, he]
  rwa [ht1, one_smul] at ht'

/-- Data on a Lie map used to compare shifted Cartan orbits. The fields
of definition of the two split groups may differ. -/
structure CellMap (p : SplitPinning G) (q : SplitPinning H) where
  lie : Additive (lieKernel G k) →+ Additive (lieKernel H l)
  bracket (x y) : lie ⁅x, y⁆ = ⁅lie x, lie y⁆
  roots : p.base.support ≃ q.base.support
  simple (a) : lie (p.pinning.rootVector a) = q.pinning.rootVector (roots a)
  negative (a : p.base.support) (x) : x ∈ weightSpace p.inclusion (-p.rootDatum.root a.val) →
    lie x ∈ weightSpace q.inclusion (-q.rootDatum.root (roots a))
  positive (g) : g ∈ kostantUPlus p → ∃ g' ∈ kostantUPlus q,
    ∀ x, lie (adjoint G k g x) = adjoint H l g' (lie x)

namespace CellMap

variable (f : CellMap p q)

theorem lowering (hw : IsUnit (Nat.card q.rootDatum.weylGroup : l))
    (hd : ∀ a, IsUnit (d a : l)) (h : ∀ a, c a = d (f.roots a)) :
    f.lie r.lowering = s.lowering := by
  unfold KostantRootMaps.lowering
  refine (map_sum f.lie _ _).trans (Fintype.sum_equiv f.roots _ _ ?_)
  intro a
  refine linked_of_double s hw hd (f.roots a)
    (f.negative a _ (LinkedRoots.tangent_mem (r.neg_weight a))) ?_
  rw [← f.simple, ← f.bracket, ← f.bracket, linked_double, map_zsmul, map_add, h]

theorem cell (hw : IsUnit (Nat.card q.rootDatum.weylGroup : l))
    (hd : ∀ a, IsUnit (d a : l)) (h : ∀ a, c a = d (f.roots a))
    {x y : Additive (lieKernel G k)} (hy : InPinnedCell p r.lowering x y) :
    InPinnedCell q s.lowering (f.lie x) (f.lie y) := by
  obtain ⟨g, hg, rfl⟩ := hy
  obtain ⟨g', hg', h'⟩ := f.positive g hg
  exact ⟨g', hg', by rw [h', map_add f.lie, f.lowering r s hw hd h]⟩

end CellMap
end PinnedOrbit

namespace LeviExtension
open GroupScheme.GaloisPointComparison

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient K Γ}
  {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {C : LocalLevi π ρ S} {C' : LocalLevi π' ρ S}
  (E : LeviExtension C.i C'.i) (U : LocalLieFamily C e) (U' : LocalLieFamily C' e)

/-- Pinned representatives become rationally conjugate when the Lie map
identifies simple vectors, scales and the Cartan vectors in the two charts. -/
theorem pinned_conjugate (f : PinnedOrbit.CellMap C.P.toSplitPinning C'.P.toSplitPinning)
    (hscale : ∀ a, U.c a = U'.c (f.roots a))
    (b : RegularParameter π ρ S) (b' : RegularParameter π' ρ S)
    {X : ToralPoint D (SeparableClosure F)} {X' : ToralPoint D (SeparableClosure K)}
    (hx : toralOrbit S X = b.val) (hx' : toralOrbit S X' = b'.val)
    (hcartan : ∀ (z : RegularCartan C.P.toSplitPinning) (z' : RegularCartan C'.P.toSplitPinning),
      z.x = C.L.coordinates X → z'.x = C'.L.coordinates X' → f.lie z.vector = z'.vector)
    (himage : f.lie ((kernelBaseChangeLinearEquiv F (SeparableClosure F) C.M
        (SeparableClosure F)).symm (GeometricLie.extend _ C.M (U.y b)).val) =
      (kernelBaseChangeLinearEquiv K (SeparableClosure K) C'.M (SeparableClosure K)).symm.toEquiv
        (GeometricLie.extend _ C'.M (E.leviLie (U.y b))).val) :
    ∃ n : rationalPoints C'.M, n • E.leviLie (U.y b) = U'.y b' := by
  obtain ⟨z, hz, -, A, -, hA, hy, -⟩ := U.represents b X hx
  obtain ⟨z', hz', -, A', -, hA', hy', -⟩ := U'.represents b' X' hx'
  refine A'.rational_move U'.r pinnedCell C'.weylM U'.units ?_ hy'
  unfold KostantChart.cell at hy ⊢
  have h := f.cell U.r U'.r C'.weylM U'.units hscale hy
  rw [hcartan z z' hz hz', hA] at h
  rw [hA']
  rw [← himage]
  exact h

end LeviExtension
end Langlands.Endoscopy.Weighted
