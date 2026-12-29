import Langlands.Endoscopy.Weighted.LeviRationalClassesProof
import Langlands.Endoscopy.Weighted.LieRationalCancellation
import Langlands.Endoscopy.Weighted.GeometricLieProof

/-! # Ambient rational classes of regular Levi vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open RationalLie StableOrbit TwistedConjugacy
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {i : M ⟶ G} {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
  (hi : (Dynamic.centralizer χ).IsRepresentedBy i) (x : Space M)

/-- Naturality of the geometric orbit map under Levi inclusion. -/
theorem target_orbit (i : M ⟶ G) (x : Space M) (s : Points K M) :
    Lie.targetMapLinear i K (s • (extend K M x).val) =
      (show Points K G from s ≫ i.hom.hom) • (extend K G (Lie.targetMapLinear i F x)).val := by
  have he : Lie.targetMapLinear i K (extend K M x).val =
      (extend K G (Lie.targetMapLinear i F x)).val := lieKernelHomLinear_map i (Algebra.ofId F K) x
  rw [← he]
  exact lieKernelHomLinear_adjoint i s _

namespace AmbientClasses

include hi in
private theorem lift_transporter
    (p : RationalPoint (leviPoints K χ) (extend K G (Lie.targetMapLinear i F x))) :
    ∃ t : Transporter (Points K M) (extend K M x),
      Lie.targetMapLinear i K (t.val • (extend K M x).val) = p.val := by
  obtain ⟨r, hr⟩ := p.property.1
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp (hi.2.ge _ r.property)
  let v := (show Points K M from s) • (extend K M x).val
  have hv : Lie.targetMapLinear i K v = p.val := by
    dsimp only [v]
    rw [target_orbit, hs]
    exact hr
  refine ⟨⟨s, fun σ => ?_⟩, hv⟩
  have : Mono i.hom.hom := hi.1
  apply Lie.targetMapLinear_injective i K
  change Lie.targetMapLinear i K (lieKernelMapLinear M σ.toAlgHom v) = _
  rw [lieKernelHomLinear_map, hv]
  exact p.property.2 σ

variable [IsGalois F K] [LocallyOfFiniteType M.X.hom]

private theorem image_endpoint (i : M ⟶ G) (t : Transporter (Points K M) (extend K M x)) :
    (extend K G (Lie.targetMapLinear i F (endpoint K M x t))).val =
      Lie.targetMapLinear i K (t.val • (extend K M x).val) := by
  rw [← extend_endpoint]
  exact (lieKernelHomLinear_map i (Algebra.ofId F K) _).symm

private def image (hi : (Dynamic.centralizer χ).IsRepresentedBy i)
    (t : Transporter (Points K M) (extend K M x)) :
    RationalPoint (leviPoints K χ) (extend K G (Lie.targetMapLinear i F x)) := by
  refine ⟨_, ?_, (extend K G (Lie.targetMapLinear i F (endpoint K M x t))).property⟩
  rw [image_endpoint, target_orbit]
  exact ⟨⟨t.val ≫ i.hom.hom, hi.2.le _ ⟨t.val, rfl⟩⟩, rfl⟩

include hi in
private theorem reflect_class
    (hinj : Function.Injective (leviClassMap K χ (extend K G (Lie.targetMapLinear i F x))))
    (s t : Transporter (Points K M) (extend K M x))
    (he : (image x hi s).val ∈ orbit (fixedGroup (K ≃ₐ[F] K) (Points K G)) (image x hi t).val) :
    rationalClass _ _ s = rationalClass _ _ t := by
  let := leviGaloisAction K χ
  have eq : (Quotient.mk _ (image x hi s) : RationalClasses (leviPoints K χ)
      (extend K G (Lie.targetMapLinear i F x))) = Quotient.mk _ (image x hi t) := by
    apply hinj
    simp only [leviClassMap, Quotient.map_mk, Quotient.eq]
    exact he
  obtain ⟨g, hg⟩ := Quotient.exact eq
  obtain ⟨r, hr⟩ := SubgroupFunctor.mem_range.mp (hi.2.ge _ g.val.property)
  have hf : ∀ σ : K ≃ₐ[F] K, σ • (show Points K M from r) = r := by
    intro σ
    apply hi.1.right_cancellation
    change (GaloisCocycle.arrow F K σ ≫ r) ≫ i.hom.hom = r ≫ i.hom.hom
    rw [Category.assoc, hr]
    exact congrArg Subtype.val (g.property σ)
  refine Quotient.sound ⟨⟨r, hf⟩, ?_⟩
  change (show Points K M from r) • t.val • (extend K M x).val = s.val • (extend K M x).val
  have : Mono i.hom.hom := hi.1
  apply Lie.targetMapLinear_injective i K
  have ha (v : Additive (lieKernel M K)) : Lie.targetMapLinear i K ((show Points K M from r) • v) =
      g.val.val • Lie.targetMapLinear i K v := by
    rw [← hr]
    exact lieKernelHomLinear_adjoint i r v
  rw [ha, ← image_endpoint, ← image_endpoint]
  exact hg

end AmbientClasses

open AmbientClasses

/-- Image of a chosen geometric Levi transporter, oriented from the base vector
towards the rational endpoint. -/
def ambientTransporter (i : M ⟶ G) (x : Space M)
    (A : LieClassPoints (Points K M) (extend K M x))
    (c : RationalClasses (Points K M) (extend K M x)) : Points K G :=
  (A.repr c).val ≫ i.hom.hom

theorem ambientTransporter_smul [IsGalois F K] [LocallyOfFiniteType M.X.hom]
    (i : M ⟶ G) (x : Space M) (A : LieClassPoints (Points K M) (extend K M x))
    (c : RationalClasses (Points K M) (extend K M x)) :
    ambientTransporter i x A c • (extend K G (Lie.targetMapLinear i F x)).val =
      (extend K G (point K M i x A c)).val := by
  rw [point_eq, image_endpoint, target_orbit]
  rfl

/-- The rational endpoints selected in the Levi meet every rational orbit of the
ambient stable class, with no repetitions. -/
theorem ambientRepresentatives [IsGalois F K] [LocallyOfFiniteType M.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (hi : (Dynamic.centralizer χ).IsRepresentedBy i) (x : Space M)
    (hs : isotropy (Points K G) (extend K G (Lie.targetMapLinear i F x)) ≤ leviPoints K χ)
    (A : LieClassPoints (Points K M) (extend K M x)) :
    LieOrbitRepresentatives (rationalPoints G)
      (rationalStableOrbit (extend K G (Lie.targetMapLinear i F x))) (point K M i x A) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine M.X.left := isAffine_of_isAffineHom M.X.hom
  have hb := leviRationalClasses F K G hG χ _ (extend K G (Lie.targetMapLinear i F x)) hs
  refine ⟨fun c => mem_orbit_of_mem_orbit_subgroup (image x hi (A.repr c)).property.1, ?_, ?_⟩
  · intro y hy
    let q : RationalPoint (Points K G) (extend K G (Lie.targetMapLinear i F x)) :=
      ⟨(extend K G y).val, hy, (extend K G y).property⟩
    obtain ⟨c, hc⟩ := hb.2 (Quotient.mk _ q)
    obtain ⟨p, rfl⟩ := Quotient.exists_rep c
    obtain ⟨t, ht⟩ := lift_transporter hi x p
    let d := rationalClass _ _ t
    obtain ⟨m, hm⟩ := (rationalClass_eq_iff K M x t (A.repr d)).mp (A.class_repr d).symm
    refine ⟨d, mem_orbit_trans (b := Lie.targetMapLinear i F (endpoint K M x t)) ?_ ?_⟩
    · apply (extend_mem_orbit_iff K y _).mp
      rw [image_endpoint, ht]
      simp only [leviClassMap, Quotient.map_mk] at hc
      exact Quotient.exact hc.symm
    · refine ⟨rationalPoints.map i m, ?_⟩
      exact (target_smul M i m _).symm.trans (congrArg (Lie.targetMapLinear i F) hm)
  · intro c d h
    exact (A.class_repr c).symm.trans ((reflect_class hi x hb.1 (A.repr d) (A.repr c)
      ((extend_mem_orbit_iff K _ _).mpr h)).symm.trans (A.class_repr d))

end Langlands.Endoscopy.Weighted.GeometricLie
