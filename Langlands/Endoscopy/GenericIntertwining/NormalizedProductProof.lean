import Langlands.Endoscopy.GenericIntertwining.NormalizedProductStatement

/-! # Multiplicativity of normalized Weyl operators at a fixed parameter -/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- The operator calculation in AGIKMS §A.6, with the left cocycle of Lemma A.6.1
and the two same-Levi identities as hypotheses. -/
theorem normalizedProduct : NormalizedProductStatement.{u, v} := by
  intro G _ _ _ _ V _ _ D E F a b w p π R R' κ₁ κ₂ κ hR hconj hcoc
  have hc := hconj a.pullback w.pullback E.toLevi b.pullback
    a.transports_pullback p.transports_pullback
  have hleft {Q : LeviParabolic D.M} {Q' : LeviParabolic E.M} (t : a.Transports Q Q')
      (x : Q.toParabolic.sections π) : t.left π κ₁ x = κ₁ • t.left π 1 x := by
    show κ₁ • (t.conjugator.left π).toIntertwiningMap x =
      κ₁ • ((1 : ℂ) • (t.conjugator.left π).toIntertwiningMap x)
    rw [one_smul]
  unfold Lift.normalizedOperator Lift.Transports.normalized
  rw [← hR D.toLevi a.pullback w.pullback, hcoc]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  have hc' : (p.transports_pullback.left π 1) (R a.pullback w.pullback (R D.toLevi a.pullback f)) =
      R' E.toLevi b.pullback ((a.transports_pullback.left π 1) (R D.toLevi a.pullback f)) :=
    congrArg (fun T : (a.pullback.toParabolic.ind π).IntertwiningMap
        (b.pullback.toParabolic.ind (a.act π)) => T (R D.toLevi a.pullback f)) hc
  show (F.map (p.cast π)) ((b.transports_pullback.left (a.act π) κ₂)
      ((p.transports_pullback.left π κ₁) (R a.pullback w.pullback (R D.toLevi a.pullback f)))) =
    (F.map (p.cast π)) ((b.transports_pullback.left (a.act π) κ₂)
      (R' E.toLevi b.pullback ((a.transports_pullback.left π κ₁) (R D.toLevi a.pullback f))))
  rw [hleft, hc', ← map_smul, ← hleft a.transports_pullback]

end Langlands.Endoscopy.GenericIntertwining
