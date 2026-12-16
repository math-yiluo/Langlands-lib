import Langlands.AlgebraicGeometry.AffineFreeLocusDescent
import Langlands.AlgebraicGeometry.FiniteFreeSchemeActionQuotient
import Mathlib.Algebra.Group.Shrink

/-! # The free action and the affine quotient on a principal open -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.AlgebraicGeometry.AffineFreeLocus

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {G : Type v} [Group G]
  (ρ : G →* (B →ₐ[A] B)) (d : A)
  (hfree : ∀ g, g ≠ 1 → algebraMap A B d ∈ Ideal.span (Set.range fun b => ρ g b - b))

include hfree in
lemma free_ring {K : Type w} [CommRing K] (y : B →+* K) (hy : y (algebraMap A B d) ≠ 0) :
    Function.Injective (fun g => y.comp (ρ g).toRingHom) := by
  intro g h he
  by_contra hne
  have hker : Ideal.span (Set.range fun b => ρ (g * h⁻¹) b - b) ≤ RingHom.ker y := by
    apply Ideal.span_le.mpr
    rintro _ ⟨b,rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero, map_mul, AlgHom.mul_apply]
    have e : y (ρ g (ρ h⁻¹ b)) = y (ρ h (ρ h⁻¹ b)) := DFunLike.congr_fun he _
    rw [e, ← AlgHom.mul_apply, ← map_mul, mul_inv_cancel, map_one, AlgHom.one_apply]
  exact hy (hker (hfree _ (mt mul_inv_eq_one.mp hne)))

lemma field_mem_base {K : Type u} [Field K] (y : A →+* K) (p : Spec (.of K)) :
    Spec.map (CommRingCat.ofHom y) p ∈ base d ↔ y d ≠ 0 := by
  change y d ∉ (show PrimeSpectrum K from p).asIdeal ↔ _
  rw [Ideal.eq_bot_of_prime (I := (show PrimeSpectrum K from p).asIdeal), Ideal.mem_bot]

include hfree in
lemma free_scheme {T : Scheme.{u}} [Nonempty T] (a : T ⟶ (source B d).toScheme) :
    Function.Injective (fun g : G => a ≫ act ρ d g⁻¹) := by
  intro g h he
  let t : T := Classical.arbitrary T
  let p := T.fromSpecResidueField t ≫ a
  obtain ⟨y, hy⟩ := Spec.map_surjective (p ≫ (source B d).ι)
  have hd : y.hom (algebraMap A B d) ≠ 0 := by
    apply (field_mem_base (algebraMap A B d) y.hom default).mp
    change Spec.map y default ∈ source B d
    rw [hy]
    exact (p default).property
  apply free_ring ρ d hfree y.hom hd
  have eq : CommRingCat.ofHom (ρ g).toRingHom ≫ y = CommRingCat.ofHom (ρ h).toRingHom ≫ y := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, hy, Category.assoc, Category.assoc]
    have e : a ≫ (source B d).ι ≫ Spec.map (CommRingCat.ofHom (ρ g).toRingHom) =
        a ≫ (source B d).ι ≫ Spec.map (CommRingCat.ofHom (ρ h).toRingHom) := by
      have e' := congrArg (fun m => m ≫ (source B d).ι) he
      simpa only [Category.assoc, act_ι, inv_inv] using e'
    simpa only [p, Category.assoc] using congrArg (fun m => T.fromSpecResidueField t ≫ m) e
  exact congrArg CommRingCat.Hom.hom eq

variable {H : Type u} [Group H] (e : H ≃* G)

/-- Reindex the free action in the universe of the scheme. The action in
`FiniteFreeSchemeAction` is written in diagrammatic order. -/
def freeAction : FiniteFreeSchemeAction H (source B d).toScheme where
  act h :=
    { hom := act ρ d (e h)⁻¹
      inv := act ρ d (e h)
      hom_inv_id := by rw [← act_mul, mul_inv_cancel, act_one]
      inv_hom_id := by rw [← act_mul, inv_mul_cancel, act_one] }
  one := by simp only [map_one, inv_one, act_one]
  mul g h := by simp only [map_mul, mul_inv_rev, act_mul]
  free a := (free_scheme ρ d hfree a).comp e.injective

/-- The specified quotient has the effective relation of the free action. -/
theorem effective [Finite H] [IsDomain B] [FaithfulSMul A B] (hd : d ≠ 0)
    (hfix : ∀ b : B, (∀ g, ρ g b = b) → ∃ a, algebraMap A B a = b) :
    IsFinite (cover B d) ∧ Etale (cover B d) ∧ Surjective (cover B d) ∧
    IsPullback (freeAction ρ d hfree e).target (freeAction ρ d hfree e).source
      (cover B d) (cover B d) := by
  have : IsAffine (source B d).toScheme :=
    IsAffineOpen.Spec_basicOpen (R := .of B) (algebraMap A B d)
  have : IsAffine (base d).toScheme := IsAffineOpen.Spec_basicOpen (R := .of A) d
  let F := freeAction ρ d hfree e
  let Q := F.quotient
  have hi : ∀ g, act ρ d g ≫ Q.map = Q.map := by
    intro g
    obtain ⟨h, hh⟩ := e.surjective g⁻¹
    have a : act ρ d (e h)⁻¹ ≫ Q.map = Q.map := Q.invariant h
    rwa [hh, inv_inv] at a
  obtain ⟨n,hn,-⟩ := desc_affine ρ d hd hfix Q.map hi
  have hf : ∀ h, (F.act h).hom ≫ cover B d = cover B d := fun h => act_cover ρ d _
  let m := Q.desc (cover B d) hf
  have hm : Q.map ≫ m = cover B d := Q.map_desc _ _
  have hmn : m ≫ n = 𝟙 _ := by
    apply Q.hom_ext
    rw [← Category.assoc, hm, hn, Category.comp_id]
  have hnm : n ≫ m = 𝟙 _ := by
    apply (desc_affine ρ d hd hfix (cover B d) (act_cover ρ d)).unique
    · rw [← Category.assoc, hn, hm]
    · rw [Category.comp_id]
  let i : Q.scheme ≅ (base d).toScheme := ⟨m,n,hmn,hnm⟩
  have hi' : Q.map ≫ i.hom = cover B d := hm
  have transfer (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (h : P Q.map) :
      P (cover B d) := by
    rw [← hi']
    have hI : IsIso i.hom := ⟨⟨n, hmn, hnm⟩⟩
    exact (P.cancel_right_of_respectsIso Q.map i.hom).mpr h
  refine ⟨transfer (@IsFinite) Q.finite, transfer (@Etale) Q.etale,
    transfer (@Surjective) Q.surjective, ?_⟩
  exact Q.isPullback.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) i
    (by simp [F]) (by simp [F]) (by simpa using hi') (by simpa using hi')

variable (hp : IsPullback (freeAction ρ d hfree e).target (freeAction ρ d hfree e).source
  (cover B d) (cover B d))

include hp in
/-- The graphs in left-action order exhibit the self-pullback as a coproduct,
including when the indexing group has a different universe from the schemes. -/
theorem graph_colimit : Nonempty (IsColimit (Cofan.mk _ (graph ρ d))) := by
  let X := (source B d).toScheme
  let f : H → Scheme.{u} := fun _ => X
  let i : (∐ f) ≅ pullback (cover B d) (cover B d) := hp.isoPullback
  have hi (h : H) : Sigma.ι f h ≫ i.hom = graph ρ d (e h)⁻¹ := by
    apply pullback.hom_ext
    · rw [Category.assoc, graph_fst, show i.hom ≫ pullback.fst _ _ = _ from hp.isoPullback_hom_fst]
      exact (freeAction ρ d hfree e).ι_target h
    · rw [Category.assoc, graph_snd, show i.hom ≫ pullback.snd _ _ = _ from hp.isoPullback_hom_snd]
      exact (freeAction ρ d hfree e).ι_source h
  refine ⟨Cofan.IsColimit.mk _ (fun s => i.inv ≫ Sigma.desc (f := f) fun h => s.inj (e h)⁻¹)
    ?_ ?_⟩
  · intro s g
    obtain ⟨h, hh⟩ := e.surjective g⁻¹
    have he : (e h)⁻¹ = g := by rw [hh, inv_inv]
    change graph ρ d g ≫ _ = s.inj g
    rw [← he, ← hi, Category.assoc, Iso.hom_inv_id_assoc, Sigma.ι_comp_desc]
  · intro s m hm
    rw [← cancel_epi i.hom, Iso.hom_inv_id_assoc]
    apply Sigma.hom_ext
    intro h
    rw [← Category.assoc, hi, Sigma.ι_comp_desc]
    exact hm _

include hp in
/-- Two points from a connected scheme above the same base map lie in a single orbit. -/
theorem connected_orbit {T : Scheme.{u}} [ConnectedSpace T]
    (a b : T ⟶ (source B d).toScheme) (hab : a ≫ cover B d = b ≫ cover B d) :
    ∃ g, a ≫ act ρ d g = b := by
  let F := freeAction ρ d hfree e
  let r := hp.lift b a hab.symm
  obtain ⟨h,c,hc⟩ := connectedHom_factor_coproduct (fun _ : H => (source B d).toScheme) r
  have ha : c = a := by
    have hr : r ≫ F.source = a := hp.lift_snd _ _ _
    rwa [← hc, Category.assoc, F.ι_source, Category.comp_id] at hr
  have hb : r ≫ F.target = b := hp.lift_fst _ _ _
  rw [← hc, ha, Category.assoc, F.ι_target] at hb
  exact ⟨(e h)⁻¹, hb⟩

end Langlands.AlgebraicGeometry.AffineFreeLocus
