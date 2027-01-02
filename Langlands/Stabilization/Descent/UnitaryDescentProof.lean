import Langlands.Stabilization.Descent.UnitaryDescent
import Langlands.Stabilization.Descent.UnitaryRationalFibreProof
import Langlands.Stabilization.TwistedElliptic.PrenormTransport

/-! # Rational descent pairs at the unitary identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme Endoscopy Endoscopy.TwistedConjugacy TwistedElliptic
open TwistedElliptic.Centralizer TwistedElliptic.EllipticClasses PrenormParameters
open UnitaryOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace UnitaryOrbit.Chart

variable (C : Chart)

/-- Every element fixing the transported identity is in its connected centralizer.
Move the fixed-point equation to the chart with Gram matrix `S`. -/
private theorem connected_of_fixed (x t : Geom C.L.group)
    (ht : (geomChart C.L.twist).conj t⁻¹ (C.q x) = C.q x) :
    t ∈ C.L.connectedPoints (C.q x) := by
  obtain ⟨b, hb, hd⟩ := C.lift_g
  let u := b * x⁻¹
  have hu : (geomChart C.L.twist).conj u⁻¹ (C.q x) = C.q b := by
    rw [q, q, TwistedInnerForm.translate, TwistedInnerForm.translate, ← TwistedSpace.conj_mul,
      show x⁻¹ * u⁻¹ = b⁻¹ by unfold u; group]
  have hid := MW.Neutral.conjugation (L := C.L) (n := u) (q := C.q x) (r := C.q b)
    (z := 1) (Subgroup.one_mem _) (hu.trans (one_mul _).symm)
  apply (hid t).mp
  rw [C.mem_connectedPoints_iff hb]
  refine ⟨C.det_m _, ?_⟩
  have hf : (geomChart C.L.twist).conj (u * t * u⁻¹)⁻¹ (C.q b) = C.q b := by
    rw [← hu, ← TwistedSpace.conj_mul, show u⁻¹ * (u * t * u⁻¹)⁻¹ = t⁻¹ * u⁻¹ by group,
      TwistedSpace.conj_mul, ht]
  have hs : C.m (C.q b) * J = S := by
    rw [hd]
    exact (unitaryTransport.1 C.a C.fourth).2.2.2.2
  rw [← hs, ← C.m_conj_mul_J, hf]

/-- At the same translated coordinate, the original lifts still witness the
readout because the two descent cochains differ by a connected element. -/
private theorem readout_of_translate {A : MW.Frame C.L} {p : MW.Parameter A C.D}
    {x : Geom C.L.group} (hp : Readout (unitaryPoint C) x p)
    (r : MW.Semisimple C.θ) (z : Geom C.L.group)
    (hz : C.D.translate z (geometricPoint r.val) = C.q x) : Readout r z p := by
  have desc := (twistedInnerForm_forall C.hG C.θ C.L C.D).2.2.2
  have hx : C.D.Descent (C.q x) (C.D.translatedCochain x) :=
    (desc _ x).mp ⟨1, rfl⟩
  have hr := (desc (geometricPoint r.val) z).mp ⟨r.val, rfl⟩
  rw [hz] at hr
  unfold Readout
  dsimp only
  rw [hz]
  refine ⟨hp.1, fun σ => ?_⟩
  obtain ⟨n, hn, hbase, hconn⟩ := hp.2 σ
  refine ⟨n, hn, hbase, ?_⟩
  have he := mul_left_cancel ((hr σ).symm.trans (hx σ))
  have hm : C.D.translatedCochain x σ * (C.D.translatedCochain z σ)⁻¹ ∈
      C.L.connectedPoints (C.q x) := by
    apply C.connected_of_fixed
    rw [mul_inv_rev, inv_inv, TwistedSpace.conj_mul, he, ← TwistedSpace.conj_mul, mul_inv_cancel]
    exact ((geomChart C.L.twist).centralizer (C.q x)).one_mem
  simpa only [← mul_assoc, inv_mul_cancel_right] using (C.L.connectedPoints (C.q x)).mul_mem hconn hm

/-- Since the stable subgroup is full, its boundary test is exactly rationality
of the endpoint. -/
private theorem mem_Y_iff (y : Geom C.G) :
    y ∈ C.inclusion.Y ↔ ∃ r : rationalPoints C.G, geometricPoint r = endpoint C.θ 1 y := by
  change IsStableTransporter C.hG C.θ 1 y ↔ _
  rw [InnerFormTransport.exists_geometricPoint_iff C.hG]
  apply forall_congr'
  intro σ
  have hσ : σ • endpoint C.θ 1 y = endpoint C.θ 1 (σ • y) := by
    simp only [endpoint, ← InnerFormTransport.geomAut_apply, smul_mul', smul_inv', fixed_geo,
      InnerFormTransport.smul_geomAut]
  have he : endpoint C.θ 1 y = (σ • y)⁻¹ * endpoint C.θ 1 (boundary (Gal ℚ) y σ) *
      C.G.affinePointsTarget C.θ.hom _ (σ • y) := by
    rw [boundary, endpoint, endpoint, map_mul, map_inv]
    group
  rw [C.geomStable_eq_full, mem_full_iff C.hG, hσ, he]
  conv_rhs => lhs; unfold endpoint
  rw [mul_left_inj, mul_right_inj, eq_comm]

/-- The transporter `x ψ(y)` takes exactly the endpoint of `y` to `q x`. -/
private theorem translate_iff (x : Geom C.L.group) (y a : Geom C.G) :
    C.D.translate (x * geomIso C.D.groupIso y) a = C.q x ↔ a = endpoint C.θ 1 y := by
  have hi (z : Geom C.L.group) : Function.Injective (C.D.translate z) := by
    intro b c h
    change z⁻¹⁻¹ * C.D.phi b * geomAut C.L.twist z⁻¹ =
      z⁻¹⁻¹ * C.D.phi c * geomAut C.L.twist z⁻¹ at h
    exact C.D.phi_injective (mul_left_cancel (mul_right_cancel h))
  have he : C.D.translate (x * geomIso C.D.groupIso y) (endpoint C.θ 1 y) = C.q x := by
    rw [q, TwistedInnerForm.translate, TwistedInnerForm.translate, PrenormTransport.phi_endpoint,
      ← TwistedSpace.conj_mul, mul_inv_rev, mul_inv_cancel_left]
  rw [← he, (hi _).eq_iff]

end UnitaryOrbit.Chart

/-- The rational MW pair parametrization based at the identity of the unitary chart. -/
theorem unitaryDescent : UnitaryDescentStatement := by
  intro C A x p hp
  have := C.hG.isAffineHom
  have := C.hG.smooth
  let D := C.inclusion
  let S := C.rationalPairs (C.q x) p
  have desc (y : D.Y) : ∃ r : MW.Semisimple C.θ, geometricPoint r.val = endpoint C.θ 1 y.val := by
    obtain ⟨r, hr⟩ := (C.mem_Y_iff y.val).mp y.property
    exact ⟨⟨r, EllipticTransport.quasiSemisimple C.θ hr.symm C.ss⟩, hr⟩
  choose r hr using desc
  let f : D.Y → S := fun y =>
    let z := x * geomIso C.D.groupIso y.val
    have h : C.D.translate z (geometricPoint (r y).val) = C.q x :=
      (C.translate_iff x y.val _).mpr (hr y)
    ⟨(r y, z), h, C.readout_of_translate hp (r y) z h⟩
  have hinj : Function.Injective f := by
    intro y w h
    have he : x * geomIso C.D.groupIso y.val = x * geomIso C.D.groupIso w.val :=
      congrArg (fun a : S => a.val.2) h
    exact Subtype.ext ((geomIso C.D.groupIso).injective (mul_left_cancel he))
  have hsurj : Function.Surjective f := by
    intro a
    let y := (geomIso C.D.groupIso).symm (x⁻¹ * a.val.2)
    have hz : x * geomIso C.D.groupIso y = a.val.2 := by
      unfold y
      rw [MulEquiv.apply_symm_apply, mul_inv_cancel_left]
    have he : geometricPoint a.val.1.val = endpoint C.θ 1 y := by
      apply (C.translate_iff x y _).mp
      rw [hz]
      exact a.property.1
    let w : D.Y := ⟨y, (C.mem_Y_iff y).mpr ⟨_, he⟩⟩
    exact ⟨w, Subtype.ext (Prod.ext (Subtype.ext (geo_injective ((hr w).trans he.symm))) hz)⟩
  refine ⟨⟨rfl, hp⟩, Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_, fun y =>
    ⟨hr y, rfl, C.returns_iff_doubleClass D C.geomStable_eq_full y⟩⟩
  refine Prod.ext (Subtype.ext (geo_injective ((hr D.base).trans ?_))) ?_
  · change endpoint C.θ 1 1 = geometricPoint 1
    rw [endpoint, inv_one, one_mul, map_one, mul_one]
  · change x * geomIso C.D.groupIso 1 = x
    rw [map_one, mul_one]

end Langlands.Stabilization.Descent
