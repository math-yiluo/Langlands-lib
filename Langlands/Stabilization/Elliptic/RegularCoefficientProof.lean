import Langlands.Stabilization.Elliptic.RegularCoefficient
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularCoefficientProof

/-! # The elliptic coefficient for split endoscopic extensions -/

namespace Langlands.Stabilization.Elliptic

open Endoscopy.Generic Endoscopy.Parameter Endoscopy.Data Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F] [NumberField F] {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- The parameter of the split datum is a continuous cocycle. The section allows
the coboundary relating it to the datum's cocycle to be evaluated continuously. -/
theorem EllipticTriple.isCocycle (A : EllipticTriple F L)
    (C : A.toGalois.D.Coordinates) : IsCocycle L A.a := by
  let c : Gal(AlgebraicClosure F/F) → ComplexGL L.n := A.D.cocycle
  obtain ⟨z, hz, ha⟩ : Cohomologous L A.a c := A.D.cohomologous
  obtain ⟨s, hs, hs'⟩ : ∃ s : Gal(AlgebraicClosure F/F) →* ComplexGL L.n × Gal(AlgebraicClosure F/F),
      Continuous s ∧ ∀ w, s w ∈ A.D.group ∧ (s w).2 = w := A.D.split
  have hd : IsCocycle L c := A.D.isCocycle
  have hz' := (center L).inv_mem hz
  have hconj : ∀ x ∈ L.group, x.1 * z * x.1⁻¹ ∈ center L := by
    intro x hx
    obtain ⟨y, hy, -⟩ := C.G.action x hx ⟨z, hz⟩
    exact hy ▸ y.property
  have he : ∀ x ∈ L.group,
      A.a x.2 = z⁻¹ * c x.2 * (x.1 * z * x.1⁻¹) := by
    intro x hx
    have hm := (center L).mul_mem (hd.2.1 x.2) (hconj x hx)
    rw [mul_assoc, ← GaloisTransfer.commute_of_mem_center (Subgroup.mem_inf.mp hm).1 hz', ha x hx]
    group
  have hs₀ : ∀ w, s w ∈ L.group := fun w => A.D.le (hs' w).1
  have ha' (w) : A.a w = z⁻¹ * c w * ((s w).1 * z * (s w).1⁻¹) := by
    simpa only [(hs' w).2] using he (s w) (hs₀ w)
  refine ⟨?_, ?_, ?_⟩
  · rw [funext ha']
    exact (continuous_const.mul hd.1).mul ((hs.fst.mul continuous_const).mul hs.fst.inv)
  · intro w
    rw [ha' w]
    exact (center L).mul_mem ((center L).mul_mem hz' (hd.2.1 w)) (hconj _ (hs₀ w))
  · intro x hx w
    have h := he (x * s w) (L.group.mul_mem hx (hs₀ w))
    rw [Prod.snd_mul, Prod.fst_mul, (hs' w).2, hd.2.2 x hx w] at h
    rw [h, he x hx, ha' w]
    group

/-- In the split case the coordinates give global data over the Galois group
itself, with the identity as projection and with trivial twisting. -/
noncomputable def EllipticTriple.coefficient (A : EllipticTriple F L)
    (C : A.toGalois.D.Coordinates) : TripleCoefficient A where
  data := {
    elliptic := A.elliptic
    cocycle := A.isCocycle C
    projection := MonoidHom.id _
    continuous := continuous_id
    dense := denseRange_id
    G := C.G
    H := C.H
    pull := LinearEquiv.refl ℤ _
    twist := fun z => ⟨z, by change z.val = 1 * z.val * 1⁻¹; simp, fun _ => rfl⟩
    θ := LinearEquiv.refl ℤ _
    descends := fun _ => rfl
    semisimple := by simp
  }
  projection := rfl

/-- Choose representatives among the split triples by restricting the equivalence
relation on general triples. -/
private theorem split_section
    (h : ∀ A : EllipticTriple F L, Nonempty (TripleCoefficient A)) :
    Nonempty (TripleSection F L) := by
  let t : Setoid (EllipticTriple F L) :=
    Setoid.comap EllipticTriple.toGalois GaloisTransfer.tripleSetoid
  refine ⟨⟨Set.range (fun q : Quotient t => q.out), ?_, fun A => Classical.choice (h A)⟩⟩
  intro A
  refine ⟨⟨(⟦A⟧ : Quotient t).out, ⟨_, rfl⟩⟩, t.symm (Quotient.mk_out A), ?_⟩
  rintro ⟨B, q, rfl⟩ hB
  apply Subtype.ext
  change q.out = (⟦A⟧ : Quotient t).out
  have hq : q = ⟦A⟧ := (Quotient.out_eq q).symm.trans (Quotient.sound hB).symm
  rw [hq]

/-- The relative Tamagawa factors and the Kottwitz coefficient for a split
elliptic triple, for all global data with identity projection. -/
theorem regularCoefficient : RegularCoefficientStatement := by
  intro F _ _ G S L hM
  have h := (GaloisTransfer.regularCoefficient S hM).2
  have hn (A : EllipticTriple F L) : Nonempty (TripleCoefficient A) :=
    (h A.toGalois).1.map A.coefficient
  refine ⟨split_section hn, fun A => ⟨hn A, fun C b => ?_⟩⟩
  obtain ⟨hG, hH, hv⟩ := ExtensionDatum.comparison_split
    (galois_hasSmallOpenSubgroups F) A.D C.data C.projection
  obtain ⟨ha, hb, hpa, hpb, hval⟩ := (h A.toGalois).2
    (ExtensionDatum.splitCoordinates (galois_hasSmallOpenSubgroups F) A.D C.data C.projection) b
  refine ⟨hG.trans ha, hH.trans hb, hpa, hpb, hv.trans (hval.trans ?_)⟩
  rw [← Nat.card_congr (ExtensionDatum.splitOut (galois_hasSmallOpenSubgroups F) A.D).toEquiv]
  rfl

end Langlands.Stabilization.Elliptic
