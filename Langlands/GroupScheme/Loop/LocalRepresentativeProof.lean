import Langlands.GroupScheme.Loop.LocalRepresentative
import Langlands.GroupScheme.Loop.CosetComparisonProof
import Langlands.AlgebraicGeometry.PointTopology.AdicSmoothPointLifting

/-! # Lifting the tautological point of the closed fibre of a disc torsor -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}

private abbrev origin (A : CommAlgCat.{u} k) :
    Spec (CommRingCat.of A) ⟶ (discSpec A).left :=
  Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)

private theorem origin_natural (f : A ⟶ B) :
    origin B ≫ (discSpecMap f).left =
      Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ origin A := by
  change Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff) ≫
    Spec.map (CommRingCat.ofHom (PowerSeries.map f.hom.toRingHom)) =
    _ ≫ Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

private theorem affine_cover {Y : Scheme.{u}} [IsAffine Y]
    (q : Y ⟶ Spec (CommRingCat.of A)) [Flat q] [Surjective q] :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
      ∃ u : Spec (CommRingCat.of B) ⟶ Y, u ≫ q = Spec.map (CommRingCat.ofHom f.hom.toRingHom) := by
  let φ := Spec.preimage (Y.isoSpec.inv ≫ q)
  let : Algebra k Γ(Y, ⊤) := (φ.hom.comp (algebraMap k A)).toAlgebra
  let f : A ⟶ CommAlgCat.of k Γ(Y, ⊤) :=
    CommAlgCat.ofHom ({ __ := φ.hom, commutes' := fun _ => rfl } : A →ₐ[k] Γ(Y, ⊤))
  refine ⟨_, f, ?_, Y.isoSpec.inv, (Spec.map_preimage _).symm⟩
  apply (flat_and_surjective_SpecMap_iff φ).mp
  unfold φ
  rw [Spec.map_preimage]
  exact ⟨inferInstance, inferInstance⟩

private theorem lift_origin (Y : Over (Spec (CommRingCat.of (PowerSeries B))))
    [IsAffine Y.left] [Smooth Y.hom]
    (v : Spec (CommRingCat.of B) ⟶ Y.left) (hv : v ≫ Y.hom = origin B) :
    Nonempty (Over.mk (𝟙 (discSpec B).left) ⟶ Y) := by
  let I : Ideal (PowerSeries B) := Ideal.span {PowerSeries.X}
  let c : B →+* PowerSeries B ⧸ I := (Ideal.Quotient.mk I).comp PowerSeries.C
  have hc : c.comp PowerSeries.constantCoeff = Ideal.Quotient.mk I := by
    ext x
    change Ideal.Quotient.mk I (PowerSeries.C (PowerSeries.constantCoeff x)) =
      Ideal.Quotient.mk I x
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
    simp
  have hp : Nonempty (RingPoint (PowerSeries B) Y (PowerSeries B ⧸ I)) := by
    refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom c) ≫ v) ?_⟩
    erw [Category.assoc, hv]
    change Spec.map (CommRingCat.ofHom c) ≫ Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    rw [← Spec.map_comp]
    exact congrArg (fun g : PowerSeries B →+* PowerSeries B ⧸ I =>
      Spec.map (CommRingCat.ofHom g)) hc
  obtain ⟨p⟩ := nonempty_ringPoint_of_quotient (PowerSeries B) Y I hp
  exact ⟨(ringTestSelfIso (PowerSeries B)).inv ≫ p⟩

variable (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] [Smooth G.X.hom]

omit [Smooth G.X.hom] in
private theorem disc_torsor_affine (x : Framed G A) : IsAffineHom x.P.X.hom := by
  have : IsAffineHom (discGroup G A).X.hom := by
    change IsAffineHom (pullback.snd G.X.hom (discSpec A).hom)
    set_option backward.isDefEq.respectTransparency false in
      exact MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›
  exact x.P.affine

private theorem section_after_cover (x : Framed G A) :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
      Nonempty (Over.mk (𝟙 (discSpec B).left) ⟶ (x.map f).P.X) := by
  have : IsAffineHom x.P.X.hom := disc_torsor_affine G x
  have : IsAffine (pullback x.P.X.hom (origin A)) :=
    isAffine_of_isAffineHom (pullback.snd x.P.X.hom (origin A))
  obtain ⟨B, f, hf, u, hu⟩ := affine_cover (k := k) (A := A) (pullback.snd x.P.X.hom (origin A))
  let P := (x.map f).P
  have : IsAffine (discSpec B).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (PowerSeries B))))
  have : IsAffineHom P.X.hom := disc_torsor_affine G (x.map f)
  have ha : IsAffine P.X.left := isAffine_of_isAffineHom P.X.hom
  have : Smooth (discGroup G B).X.hom :=
    inferInstanceAs (Smooth (pullback.snd G.X.hom (discSpec B).hom))
  have hs : Smooth P.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul _ P.X
    P.flat P.surjective inferInstance P.isIso_leftSMul
  let v : Spec (CommRingCat.of B) ⟶ P.X.left :=
    pullback.lift (u ≫ pullback.fst x.P.X.hom (origin A)) (origin B) (by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hu, origin_natural])
  exact ⟨B, f, hf, @lift_origin k B P.X ha hs v (pullback.lift_snd _ _ _)⟩

/-- One faithfully flat coefficient change suffices to obtain a loop representative. -/
theorem localRepresentative : LocalRepresentativeStatement.{u} := by
  intro k G ha hs A x
  induction x using Quotient.inductionOn with
  | _ y =>
    obtain ⟨B, f, hf, h⟩ := section_after_cover G y
    obtain ⟨c, hc⟩ := ((cosetImage G B).2 (y.map f)).mpr h
    obtain ⟨g, rfl⟩ := Quotient.exists_rep c
    exact ⟨B, f, hf, g, hc.symm⟩

end Langlands.GroupScheme.Loop
