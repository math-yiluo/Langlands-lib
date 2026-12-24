import Langlands.Endoscopy.Weighted.DiagramForwardRestrictedClasses
import Langlands.Endoscopy.Weighted.DiagramLeviShiftProof

/-! # Ordinary rational classes on the covering Lie algebras -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GroupScheme RationalLie MulAction
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n r s : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p}

namespace DiagramShiftData

variable (D : DiagramShiftData I n) (U : Set h.lie)

/-- Conjugacy by the full rational Levi, read through the differential of
the covering map. The points being classified belong to the covering Lie algebra. -/
def rationalRel : Setoid (I.classOf U) :=
  Setoid.comap (fun x : I.classOf U => Lie.targetMapLinear D.f F x.val)
    (orbitRel (rationalPoints n.group) n.lie)

/-- The ordinary rational classes, prior to refinement by the covering group. -/
abbrev rationalClasses := Quotient (D.rationalRel U)

/-- The ordinary class of a rational covering Lie point. -/
def rationalClass (x : I.classOf U) : D.rationalClasses U := Quotient.mk _ x

variable {U}

theorem rationalClass_shift_iff {Zbar : g.lie} {Z : n.lie} (hZ : D.Transports Zbar Z)
    (x y : I.classOf U) :
    D.rationalClass U x = D.rationalClass U y ↔
      ∃ k : rationalPoints n.group, k • D.shift Z x.val = D.shift Z y.val := by
  obtain ⟨w, -, hc⟩ := hZ
  rw [eq_comm, rationalClass, rationalClass, Quotient.eq]
  change (∃ k : rationalPoints n.group, k • Lie.targetMapLinear D.f F x.val =
    Lie.targetMapLinear D.f F y.val) ↔ _
  refine exists_congr fun k => ?_
  change _ ↔ adjoint n.group F (AffineWeil.sectionsCoeffEquiv F n.group k)
    (Lie.targetMapLinear D.f F x.val + Z) = Lie.targetMapLinear D.f F y.val + Z
  rw [map_add, DiagramLeviShiftProof.adjoint_central hc, add_left_inj]
  rfl

variable [CharZero F] [IsAlgClosure F K]

/-- The rational Levi acts on the covering Lie algebra through the unique
linear action intertwining the differential and the adjoint action. -/
@[instance_reducible] def ordinaryAction : MulAction (rationalPoints n.group) p.lie :=
  let φ := (diagramLeviCover D.f D.cover).1.2.exists.choose
  let ψ := φ.comp (AffineWeil.sectionsCoeffEquiv F n.group).toMonoidHom
  { smul k x := ψ k x
    one_smul x := by
      change ψ 1 x = x
      rw [map_one, Module.End.one_apply]
    mul_smul k l x := by
      change ψ (k * l) x = ψ k (ψ l x)
      rw [map_mul, Module.End.mul_apply] }

/-- For any action intertwining the covering differential with the adjoint
action, this is the orbit quotient for that action on the covering points. -/
theorem rationalClass_action_iff [MulAction (rationalPoints n.group) p.lie]
    (hact : ∀ (k : rationalPoints n.group) (x : p.lie),
      Lie.targetMapLinear D.f F (k • x) = k • Lie.targetMapLinear D.f F x)
    (x y : I.classOf U) :
    D.rationalClass U x = D.rationalClass U y ↔
      ∃ k : rationalPoints n.group, k • x.val = y.val := by
  rw [eq_comm, rationalClass, rationalClass, Quotient.eq]
  change (∃ k : rationalPoints n.group, k • Lie.targetMapLinear D.f F x.val =
    Lie.targetMapLinear D.f F y.val) ↔ _
  refine exists_congr fun k => ?_
  rw [← hact, (diagramLeviCover D.f D.cover).1.1.eq_iff]

theorem rationalClass_eq_iff (x y : I.classOf U) :
    letI := D.ordinaryAction
    D.rationalClass U x = D.rationalClass U y ↔
      ∃ k : rationalPoints n.group, k • x.val = y.val := by
  let _ := D.ordinaryAction
  exact D.rationalClass_action_iff
    (fun k z => (diagramLeviCover D.f D.cover).1.2.exists.choose_spec
      (AffineWeil.sectionsCoeffEquiv F n.group k) z) x y

end DiagramShiftData

namespace DiagramForwardRestrictedShift

variable {D : DiagramShiftData I n}
  {E : DiagramForwardEllipticFace I r} (T : DiagramForwardRestrictedShift D E s)
  {U : Set h.lie} {Zbar : g.lie} (H : T.IdentifiesClasses U Zbar)

/-- The inclusion of the covering Lie loci in (4). -/
def includePoint (x : E.small.classOf U) : I.classOf U :=
  ⟨Lie.targetMapLinear E.face.incl F x.val, H.2.1 x.property⟩

theorem includePoint_iff (x y : E.small.classOf U) :
    D.rationalClass U (T.includePoint H x) = D.rationalClass U (T.includePoint H y) ↔
      T.small.rationalClass U x = T.small.rationalClass U y := by
  obtain ⟨Z, hs, hd, -, htr, -, -⟩ := H.2.2
  rw [D.rationalClass_shift_iff hd, T.small.rationalClass_shift_iff hs]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨l, -, hl⟩ := (htr x.val x.property y.val y.property k).mp hk
    exact ⟨l, hl⟩
  · rintro ⟨l, hl⟩
    exact ⟨_, (htr x.val x.property y.val y.property _).mpr ⟨l, rfl, hl⟩⟩

/-- The bijection (4), induced by the actual inclusion of covering Levis. -/
def classEquiv : T.small.rationalClasses U ≃ D.rationalClasses U := by
  let f : T.small.rationalClasses U → D.rationalClasses U :=
    Quotient.map (T.includePoint H) (fun x y hxy =>
      Quotient.exact ((T.includePoint_iff H x y).mpr (Quotient.sound hxy)))
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => exact (T.includePoint_iff H x y).mp
  · intro y
    induction y using Quotient.inductionOn with
    | _ y =>
      obtain ⟨Z, -, hd, -, -, hcov, -⟩ := H.2.2
      obtain ⟨x, hx, k, hk⟩ := hcov y.val y.property
      exact ⟨T.small.rationalClass U ⟨x, hx⟩,
        (D.rationalClass_shift_iff hd (T.includePoint H ⟨x, hx⟩) y).mpr ⟨k, hk⟩⟩

theorem classEquiv_apply (x : E.small.classOf U) :
    T.classEquiv H (T.small.rationalClass U x) = D.rationalClass U (T.includePoint H x) := rfl

end DiagramForwardRestrictedShift
end Langlands.Endoscopy.Weighted
