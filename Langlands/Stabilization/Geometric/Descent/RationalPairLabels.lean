import Langlands.Stabilization.Geometric.Descent.RationalEquivalence
import Langlands.Stabilization.Geometric.UnipotentHeightCorrection
import Langlands.Stabilization.Geometric.RationalTorusFibreProof

/-! # Ambient orbital labels of simultaneous classes -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {q : GlobalCentralExtension G Q} {S : Finset (Place F)}
    {K : ∀ i, Levels (G.component i).G} {i : G.Index} {s s' : (G.component i).points}
    {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}

theorem RationalPair.InNeutral.commute {t : G.ComponentPoints S (G.indices S i)}
    (ht : RationalPair.InNeutral S G i s t) : Commute (G.rationalAt S i s) t := by
  apply (mem_range_localCentralizerInclusion _ _).mp
  choose a ha using ht
  refine ⟨fun v => rationalPoints.map (identityComponentι _) (a v), ?_⟩
  funext v
  change rationalPoints.map (fullCentralizer _ _).hom
    (rationalPoints.map (identityComponentι _) (a v)) = t v
  simpa only [neutralι, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using ha v

/-- The diagonal point of the full Jordan product. -/
def RationalPairs.localPoint (S : Finset (Place F)) (a : RationalPairs G) : G.Points S :=
  ⟨G.indices S a.1, G.rationalAt S a.1 a.2.2.element⟩

namespace SameRationalClass

private theorem kernel_embed (z : rationalPoints q.kernel.Z.toGrp) :
    ∃ w : rationalPoints q.globalKernel.Z.toGrp, rationalPoints.map (q.globalKernel.embed i) w =
      rationalPoints.map (q.kernel.embed i) z := by
  have aux (Z : CentralTorus G.toMultipleGroup) (he : q.globalKernel.toCentralTorus = Z)
      (u : rationalPoints Z.Z.toGrp) :
      ∃ w : rationalPoints q.globalKernel.Z.toGrp, rationalPoints.map (q.globalKernel.embed i) w =
        rationalPoints.map (Z.embed i) u := by
    subst Z
    exact ⟨u, rfl⟩
  exact aux _ q.kernel_eq z

private theorem conjugate_product {p : RationalPair G i s} {p' : RationalPair G i s'}
    (z : rationalPoints q.kernel.Z.toGrp) (g : (G.component i).points)
    (hg : g⁻¹ * s' * g = rationalPoints.map (q.kernel.embed i) z * s)
    (w : rationalPoints q.globalKernel.Z.toGrp)
    (hw : rationalPoints.map (q.globalKernel.embed i) w = rationalPoints.map (q.kernel.embed i) z)
    (t : G.ComponentPoints S (G.indices S i)) (ht : RationalPair.InNeutral S G i s' t)
    (hu : MulAut.conj (t * G.rationalAt S i g) (p.unipotentAt S) = p'.unipotentAt S) :
    G.rationalAt S i p'.element =
      q.globalKernel.embedAt S (G.indices S i) (q.globalKernel.rationalAt S w) *
        MulAut.conj (t * G.rationalAt S i g) (G.rationalAt S i p.element) := by
  have h₁ : s' = rationalPoints.map (q.kernel.embed i) z * (g * s * g⁻¹) := by
    have hh := reverse_conj (q := q) hg
    rw [inv_inv, map_inv] at hh
    rw [hh, mul_inv_cancel_left]
  have h₂ : G.rationalAt S i s' =
      q.globalKernel.embedAt S (G.indices S i) (q.globalKernel.rationalAt S w) *
        MulAut.conj (G.rationalAt S i g) (G.rationalAt S i s) := by
    rw [h₁, q.globalKernel.embedAt_rationalAt, hw, map_mul, map_mul, map_mul, map_inv,
      MulAut.conj_apply]
  have h₃ : G.rationalAt S i s' =
      q.globalKernel.embedAt S (G.indices S i) (q.globalKernel.rationalAt S w) *
        MulAut.conj (t * G.rationalAt S i g) (G.rationalAt S i s) := by
    have he := congrArg (MulAut.conj t) h₂
    rw [map_mul, q.globalKernel.conj_embedAt, MulAut.conj_apply t (G.rationalAt S i s'),
      ht.commute.eq.symm, mul_inv_cancel_right] at he
    rw [map_mul, MulAut.mul_apply]
    exact he
  have prod {x : (G.component i).points} (a : RationalPair G i x) :
      G.rationalAt S i a.element = G.rationalAt S i x * a.unipotentAt S := by
    rw [RationalPair.unipotentAt, map_mul, map_inv, mul_inv_cancel_left]
  rw [prod p', prod p, h₃, ← hu, map_mul (MulAut.conj _), mul_assoc]

theorem mem_orbit {a b : RationalPairs G} (h : SameRationalClass q S K a b)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S) :
    b.localPoint S ∈ q.globalKernel.orbit (q.globalKernel.domain S)
      (a.localPoint S).1 (a.localPoint S).2 := by
  cases h with
  | @of_conj j x y p p' w hw k hk t ht hu =>
    let f := t * G.rationalAt S j k
    let u₀ := G.rationalAt S j p.element
    obtain ⟨a, ha⟩ := (q.globalKernel.heightCorrection hS).conjugator
      (G.indices S j) u₀ (MulAut.conj f u₀) (fun v => isConj_iff.mpr ⟨f v, rfl⟩)
    obtain ⟨w', hw'⟩ := kernel_embed (i := j) w
    refine ⟨q.globalKernel.rationalAt S w', a, congrArg (Sigma.mk (G.indices S j)) ?_⟩
    change G.rationalAt S j p'.element = _ * MulAut.conj a.val u₀
    rw [ha]
    exact conjugate_product (q := q) w k hk w' hw' t ht hu

theorem orbitalClass_eq {a b : RationalOrbit χ S}
    (h : SameRationalClass q S K ⟨a.i, a.s, a.pair⟩ ⟨b.i, b.s, b.pair⟩) :
    a.orbitalClass = b.orbitalClass := by
  apply Subtype.ext
  exact (q.globalKernel.orbit_eq_of_point (c := a.orbitalClass) (h.mem_orbit a.arch)).symm

theorem label_eq {y y' : InvariantRow A} (h : SameRationalClass q S K y.key y'.key) :
    y.label = y'.label :=
  congrArg A.orbital (h.orbitalClass_eq (a := y.rep) (b := y'.rep))

end SameRationalClass
end Langlands.Stabilization.Geometric.Descent
