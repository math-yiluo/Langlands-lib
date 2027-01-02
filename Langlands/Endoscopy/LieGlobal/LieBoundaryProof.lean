import Langlands.Endoscopy.LieGlobal.LieBoundary
import Langlands.Endoscopy.StableOrbit.ParametrizationProof
import Langlands.Ngo.LieOrbital

/-! # Continuous centralizer cohomology of a rational Lie orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme Weighted.GeometricLie StableOrbit Stabilization.TwistedElliptic
open GaloisH1

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace LieBoundary

variable {k : Type u} [Field k] {G T : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] {X : Additive (lieKernel G k)} {i : T ⟶ G}
  (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i)

local notation "K" => AlgebraicClosure k
local notation "x₀" => extend K G X
local notation "Tr" => Transporter (Geom G) x₀

include hi

omit [IsAffine G.X.left] in
private theorem inj : Function.Injective (onPoints i) := by
  let := hi.1
  exact fun _ _ h => (cancel_mono i.hom.hom).mp h

private theorem mem (a : Geom G) :
    a ∈ isotropy (Geom G) x₀ ↔ ∃ t : Geom T, onPoints i t = a := by
  change a ∈ isotropy (Geom G) x₀ ↔ a ∈ (SubgroupFunctor.range i).carrier
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)))
  rw [hi.2, Lie.mem_elementCentralizer_adjoint_iff]
  rfl

variable [LocallyOfFiniteType G.X.hom]

private theorem lift (g : Tr) :
    ∃ z : GaloisZ1 T, ∀ σ : Gal k, onPoints i (z.val.val σ) = g.val⁻¹ * (σ • g.val) := by
  have h (σ : Gal k) : ∃ t, onPoints i t = g.val⁻¹ * (σ • g.val) :=
    (mem hi _).mp ((transporterCocycle _ _ g).val σ).property
  choose z hz using h
  refine ⟨⟨⟨z, ?_⟩, ?_⟩, hz⟩
  · intro σ τ
    apply inj hi
    rw [map_mul, onPoints_smul, hz, hz, hz, mul_smul, smul_mul', smul_inv']
    group
  · have hc : IsLocallyConstant (fun σ : Gal k => σ • g.val) :=
      GaloisPoint.conjugate_isLocallyConstant k K G g.val
    rw [IsLocallyConstant.iff_eventually_eq] at hc ⊢
    intro σ
    filter_upwards [hc σ] with τ hτ
    apply inj hi
    rw [hz, hz, hτ]

private theorem class_iff (g h : Tr) (z w : GaloisZ1 T)
    (hz : ∀ σ : Gal k, onPoints i (z.val.val σ) = g.val⁻¹ * (σ • g.val))
    (hw : ∀ σ : Gal k, onPoints i (w.val.val σ) = h.val⁻¹ * (σ • h.val)) :
    rationalClass _ _ g = rationalClass _ _ h ↔
      (Quotient.mk _ z : GaloisH1 T) = Quotient.mk _ w := by
  obtain ⟨e, he⟩ := parametrization (Gal k) (Geom G) _ x₀
    (GaloisPoint.conjugate_isLocallyConstant k K G)
  rw [← e.injective.eq_iff, Subtype.ext_iff, Subtype.ext_iff, he, he, Quotient.eq, Quotient.eq]
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨t, ht⟩ := (mem hi a.val).mp a.property
    refine ⟨t, fun σ => inj hi ?_⟩
    rw [map_mul, map_mul, map_inv, onPoints_smul, ht, hz, hw]
    exact congrArg Subtype.val (ha σ)
  · rintro ⟨t, ht⟩
    refine ⟨⟨_, (mem hi _).mpr ⟨t, rfl⟩⟩, fun σ => Subtype.ext ?_⟩
    change h.val⁻¹ * (σ • h.val) =
      (onPoints i t)⁻¹ * (g.val⁻¹ * (σ • g.val)) * σ • onPoints i t
    rw [← hw, ht σ, map_mul, map_mul, map_inv, onPoints_smul, hz]

omit [LocallyOfFiniteType G.X.hom] in
private theorem realizes (z : GaloisZ1 T)
    (hz : GaloisH1.map i (Quotient.mk _ z) = neutral G) :
    ∃ g : Tr, ∀ σ : Gal k, onPoints i (z.val.val σ) = g.val⁻¹ * (σ • g.val) := by
  change (Quotient.mk _ (push i z) : GaloisH1 G) = neutral G at hz
  obtain ⟨g, hg⟩ := Quotient.exact hz.symm
  have h (σ : Gal k) : onPoints i (z.val.val σ) = g⁻¹ * (σ • g) := by
    exact (hg σ).trans (by rw [mul_one])
  refine ⟨⟨g, ?_⟩, h⟩
  intro σ
  have hs : (g⁻¹ * (σ • g)) • (x₀).val = (x₀).val := (mem hi _).mpr ⟨_, h σ⟩
  rw [smul_distrib_smul, (x₀).property σ]
  rw [mul_smul, inv_smul_eq_iff] at hs
  exact hs

end LieBoundary

open LieBoundary

theorem lieBoundary : LieBoundaryStatement.{u} := by
  intro k _ _ G T _ _ X i hi
  let x := extend (AlgebraicClosure k) G X
  let r := classTransporter (Geom G) x
  choose z hz using LieBoundary.lift hi
  let d : LieClasses (AlgebraicClosure k) X → GaloisH1.Kernel i := fun c =>
    ⟨Quotient.mk _ (z (r c)), by
      symm
      apply Quotient.sound
      refine ⟨(r c).val, fun σ => ?_⟩
      change onPoints i ((z (r c)).val.val σ) = (r c).val⁻¹ * 1 * (σ • (r c).val)
      rw [mul_one, hz]⟩
  have hr (c) : rationalClass (Geom G) x (r c) = c := rationalClass_classTransporter c
  have hd (g : Transporter (Geom G) x) (w : GaloisZ1 T)
      (hw : ∀ σ : Gal k, onPoints i (w.val.val σ) = g.val⁻¹ * (σ • g.val)) :
      (d (rationalClass _ _ g)).val = Quotient.mk _ w :=
    (class_iff hi _ g _ w (hz _) hw).mp (hr _)
  refine ⟨Equiv.ofBijective d ⟨?_, ?_⟩, fun g => ⟨z g, hd g _ (hz g), hz g⟩⟩
  · intro c b h
    have he := (class_iff hi (r c) (r b) _ _ (hz _) (hz _)).mpr (congrArg Subtype.val h)
    exact (hr c).symm.trans (he.trans (hr b))
  · rintro ⟨a, ha⟩
    obtain ⟨w, rfl⟩ := Quotient.exists_rep a
    obtain ⟨g, hg⟩ := realizes hi w ha
    exact ⟨rationalClass _ _ g, Subtype.ext (hd g w hg)⟩

end Langlands.Endoscopy.LieGlobal
