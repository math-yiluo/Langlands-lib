import Langlands.Endoscopy.Weighted.CoverClassOrders
import Langlands.Endoscopy.Weighted.CoverToralLift
import Langlands.Endoscopy.Weighted.CoverPowerPreimage

/-! # The character isogeny for the centralizers in a covering chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie
open GroupScheme CentralProjection TorusIndex CharZeroLocalField
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

variable {F : Type u} [Field F] {G D H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {Y : Space G} {X : Space H}

/-- Conjugating the inclusion leaves the representing torus itself unchanged. -/
def StabilizerTorus.translate [LocallyOfFiniteType G.X.hom]
    (V : StabilizerTorus Y) (g : rationalPoints G) : StabilizerTorus (g • Y) := by
  let e := G.innerIso g
  refine ⟨V.torus, V.incl ≫ e.hom, V.maximal.comp_iso e, ?_⟩
  rw [GradedNilpotent.smul_eq_targetMapLinear_innerIso]
  have he : Lie.targetMap e.symm.hom F (Lie.targetMap e.hom F Y.toMul) = Y.toMul :=
    congrArg Additive.toMul (Lie.targetMapLinear_hom_inv e F Y)
  have hz := Lie.elementCentralizer_comap_iso e.symm (Lie.targetMap e.hom F Y.toMul)
  rw [he] at hz
  exact hz ▸ V.represents.comp_iso e

open GroupScheme.Lie in
omit [IsAffineHom G.X.hom] in
theorem StabilizerTorus.central_le (V : StabilizerTorus Y)
    {Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G} (hz : IsCentral z) :
    SubgroupFunctor.range z ≤ SubgroupFunctor.range V.incl := by
  rw [V.represents.2]
  intro U b hb
  obtain ⟨x,rfl⟩ := SubgroupFunctor.mem_range.mp hb
  rw [mem_elementCentralizer]
  intro A _ _ a
  simpa only [constant, affineMap_apply, Category.assoc] using
    commute_of_mem_center (hz _ (constant Z (a ≫ x)))
      (lieKernelMap G (Algebra.ofId F A) Y.toMul).val

namespace CoverReduction.PowerData

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {d : D ⟶ G} {π : H ⟶ D} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  {A : CoverReduction (π ≫ d) M N} (B : A.PowerData)

theorem exponent_pos : 0 < B.n := by
  apply Nat.pos_of_ne_zero
  intro h
  exact (residueChar_prime F).coprime_iff_not_dvd.mp B.coprime (h.symm ▸ dvd_zero _)

variable [CharZero F] (hc : IsSimplyConnectedDerivedCover d π)
  {p : Space G →ₗ[F] Space H} (hp : IsCoverLieProjection (π ≫ d) M N p)

include hc hp in
theorem preimage_eq (A : CoverReduction (π ≫ d) M N) (V : StabilizerTorus Y)
    (W : StabilizerTorus X) (hx : X = p Y) :
    (SubgroupFunctor.range V.incl).comap (π ≫ d) = SubgroupFunctor.range W.incl := by
  rw [V.represents.2, W.represents.2, ← CoverDifferential.centralizer_comap hc]
  let f := Lie.targetMapLieHom (π ≫ d) F
  have hz : ∀ Z : Space G, ⁅Y - f X, Z⁆ = 0 := by rw [hx]; exact hp.central Y
  obtain ⟨z,he⟩ := (A.lie (Y - f X)).mpr hz
  have htop : Lie.elementCentralizer G (Y - f X).toMul = ⊤ := by
    rw [← he]
    apply Lie.elementCentralizer_eq_top_of_mem_center_lie
    exact A.central _ z.toMul.val
  have h := CoverDifferential.central_mul (Y - f X).toMul (Lie.targetMap (π ≫ d) F X.toMul) htop
  change Lie.elementCentralizer G (Y - f X + f X).toMul = _ at h
  rw [sub_add_cancel] at h
  rw [h]

include hc hp B in
theorem stabilizer_section (V : StabilizerTorus Y) (W : StabilizerTorus X) (hx : X = p Y) :
    ∃ f : CommGroupScheme.prod A.centerTorus W.torus ⟶ V.torus,
      Nonempty (PowerSection (CommGroupScheme.groupHom f) B.n) := by
  have h (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ H.X) :
      x ≫ (π ≫ d).hom.hom ∈ (SubgroupFunctor.range V.incl).carrier U ↔
        x ∈ (SubgroupFunctor.range W.incl).carrier U := by
    rw [← preimage_eq hc hp A V W hx]
    exact SubgroupFunctor.mem_comap.symm
  obtain ⟨f,_,hf⟩ := B.sectionMap.onProduct (Z := A.centerTorus) (W := W.torus)
    (T := V.torus) (w := W.incl) (v := V.incl) (hz := A.central)
    W.represents.1 V.represents.1 (V.central_le A.central) h
  exact ⟨f,hf⟩

/-- The three geometric character lattices at a projected Lie vector.
The lower torus can be transported to the representative used upstairs. -/
def stabilizerIsogeny [LocallyOfFiniteType G.X.hom]
    (V : StabilizerTorus Y) (W : StabilizerTorus X)
    (g : rationalPoints G) (hx : X = p (g • Y)) :
    ProductIsogeny (characterLattice.galoisRepresentation F (SeparableClosure F) V.torus)
      (characterLattice.galoisRepresentation F (SeparableClosure F) A.centerTorus)
      (characterLattice.galoisRepresentation F (SeparableClosure F) W.torus) := by
  let h := B.stabilizer_section hc hp (V.translate g) W hx
  exact ofPowerSection (SeparableClosure F) B.exponent_pos h.choose (Classical.choice h.choose_spec)

end CoverReduction.PowerData
end Langlands.Endoscopy.Weighted.RationalLie
