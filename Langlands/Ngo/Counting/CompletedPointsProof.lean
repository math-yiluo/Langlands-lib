import Langlands.Ngo.Counting.CompletedPoints
import Langlands.Ngo.Counting.CompletedFixedProof
import Langlands.Ngo.Counting.PeriodicPointsProof
import Langlands.Ngo.Counting.LocalFrobeniusProof
import Langlands.GroupScheme.ComponentGaloisContinuityProof
import Langlands.GroupScheme.GaloisPointTower

/-! # Comparison of periodic and fixed points over the completed unramified field -/

namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion
open Function Endoscopy.TwistedConjugacy TwistedCoset GaloisPoint

universe u

private lemma on_fixed {Γ B R : Type*} [Group Γ] [Group B] [MulDistribMulAction Γ B]
    [Group R] (I : Subgroup Γ) (ρ : fixedGroup I B ≃* fixedGroup I B)
    (hρ : ∀ a, ρ a = a ↔ a.val ∈ fixedGroup Γ B) (s : R ≃* R)
    (J : fixedGroup I B →* R) (hi : Injective J) (he : ∀ a, J (ρ a) = s (J a))
    (hs : ∀ x : R, IsFixedPt s x → ∃ a, J a = x) :
    ∃ e : fixedGroup Γ B ≃* rational s, ∀ b a, b.val = a.val → (e b).val = J a := by
  let i : fixedGroup Γ B →* fixedGroup I B :=
    Subgroup.inclusion (show fixedGroup Γ B ≤ fixedGroup I B from fun _ h g => h g.val)
  have hf (b : fixedGroup Γ B) : J (i b) ∈ rational s := by
    change s (J (i b)) = J (i b)
    rw [← he, (hρ (i b)).mpr b.property]
  let f := (J.comp i).codRestrict (rational s) hf
  have hinj : Injective f := by
    intro a b h
    have h' : i a = i b := hi (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun t : fixedGroup I B => t.val) h')
  have hsurj : Surjective f := by
    intro x
    obtain ⟨a, ha⟩ := hs x.val x.property
    have hfix : ρ a = a := hi (by rw [he, ha]; exact x.property)
    exact ⟨⟨a.val, (hρ a).mp hfix⟩, Subtype.ext ha⟩
  exact ⟨MulEquiv.ofBijective f ⟨hinj, hsurj⟩,
    fun b a h => congrArg J (show i b = a from Subtype.ext h)⟩

private lemma extend_map {F K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] (G : GroupScheme (Spec (CommRingCat.of F)))
    (j : K →ₐ[F] L) (p : G.affinePoints (CommAlgCat.of F F)) :
    G.affinePointMap (CommAlgCat.ofHom j) (extend F K G p) = extend F L G p := by
  have h : j.comp (Algebra.ofId F K) = Algebra.ofId F L := by ext
  exact (Lie.affineMap_comp G (Algebra.ofId F K) j p).symm.trans
    (congrArg (fun f => Lie.affineMap G f p) h)

private lemma point_lc (F K : Type u) [Field F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (x : G.affinePoints (CommAlgCat.of F K)) :
    IsLocallyConstant (fun g : Gal(K/F) => g • x) := by
  obtain ⟨E, hE, hfix⟩ := IdentityComponent.exists_finite_fixing_algHoms F K
    (fun _ : PUnit.{u+1} => coordinates F G K x)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have ho := E.fixingSubgroup_isOpen.preimage
    (show Continuous (fun τ => σ⁻¹ * τ) from continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (x := σ) (by simp)] with τ hτ
  have he : (σ⁻¹ * τ) • x = x := by
    apply (coordinates F G K).injective
    ext a
    change coordinates F G K (conjugate F K G (σ⁻¹ * τ) x) a = _
    rw [coordinates_conjugate]
    exact DFunLike.congr_fun (hfix _ hτ PUnit.unit) a
  simpa only [← mul_smul, mul_inv_cancel_left] using congrArg (σ • ·) he

set_option maxHeartbeats 800000 in
/-- The coefficient comparison over the completed field identifies both
periodic points and fixed points for each lift of geometric Frobenius. -/
theorem completedPoints : CompletedPointsStatement.{u} := by
  intro F _ _ _ _ K I U L f φ
  obtain ⟨hex, haction⟩ := localFrobenius.{u,u,u} F K
  refine ⟨hex, fun Fr hFr => ?_⟩
  obtain ⟨hlift, hinv⟩ := haction Fr hFr
  obtain ⟨j, ⟨hj, hj'⟩, _⟩ := completedFixed F
  obtain ⟨heq, hbase⟩ := hj' Fr hlift
  let σ := completedFieldAut F (Fr.restrictNormal U)
  have hfixed (x : L) (hx : σ x = x) : ∃ a, j a = x := by
    obtain ⟨c, rfl⟩ := (hbase x).mp hx
    exact ⟨algebraMap F U c, j.commutes c⟩
  refine ⟨hlift, j, hj, ?_⟩
  intro G _ _ B A R s
  obtain ⟨ρ, ⟨hρ, hp, hrat⟩, _⟩ := hinv B (point_lc F K G)
  obtain ⟨J, ⟨hcommon, hi, hs, he⟩, _⟩ := periodicPoints F K I Fr hlift L j σ heq hfixed G
  have hc : Semiconj J ρ s := he ρ hρ
  refine ⟨ρ, J, hρ, hcommon, hi, hc, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨n, hn, hx⟩
      exact hs x n hn hx
    · rintro ⟨a, rfl⟩
      obtain ⟨n, hn, ha⟩ := hp a
      exact ⟨n, hn, ha.map hc⟩
  · obtain ⟨e, he'⟩ := on_fixed I ρ hrat s J hi hc (fun x hx =>
      hs x 1 Nat.one_pos (hx.isPeriodicPt 1))
    refine ⟨e, he', ?_⟩
    intro p b hb
    let a : A := ⟨b.val, fun i => b.property i.val⟩
    obtain ⟨q, hq, hq'⟩ := hcommon a
    have hqp : q = extend F U G p := relativeExtend_injective F U K G
      (hq.trans (hb.trans (extend_map G U.val p).symm))
    rw [he' b a rfl, ← hq', hqp]
    exact extend_map G j p

end Langlands.Ngo.Counting
