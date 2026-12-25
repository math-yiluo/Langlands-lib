import Langlands.Endoscopy.CoTempered.MixedComparisonAssembly

/-! # Reduction of the mixed comparison assembly to its two component statements -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR
open scoped Classical

universe u v w i g r o a l

namespace MixedComparisonAssembly

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K}

private theorem dual_cast (J : B.Duality) {G H : B.C.G} (e : G = H) (π : B.S.Irr G) :
    HEq (J.dual H (Equiv.cast (congrArg B.S.Irr e) π)) (J.dual G π) := by
  subst e
  rfl

private theorem sign_cast (J : B.Duality) {G H : B.C.G} (e : G = H) (π : B.S.Irr G) :
    J.sign H (Equiv.cast (congrArg B.S.Irr e) π) = J.sign G π := by
  subst e
  rfl

private theorem mixedFactor_dual_sign_mk {R : InfinitesimalData.{u,v,w,l} B.C} {x y : Key K}
    {L M : Multiset B.C.Block} (k : Key K) (f : (B.P x).Factor L) (h : B.P k = f.param)
    (k' : Key K) (f' : (B.P y).Factor M) (h' : B.P k' = f'.param)
    (X : B.AubertRow R k') (J : B.Duality) (align : k = X.swap.original)
    (hb : Function.Surjective (J.dual (B.P k').group))
    (hj : ∀ π, J.sign (B.P k').group π ^ 2 = 1)
    (hp : B.Presents X.swap.original) (ha : X.Assigned J) (hs : X.Star J) :
    (∀ π, HEq ((PacketTable.Side.mixedFactor ⟨k, f, h⟩ ⟨k', f', h'⟩ X J align hb hj hp ha hs).dual
      π) (J.dual f.param.group π)) ∧
    (PacketTable.Side.mixedFactor ⟨k, f, h⟩ ⟨k', f', h'⟩ X J align hb hj hp ha hs).sign =
      J.sign f.param.group := by
  subst align
  obtain ⟨_, _, _, _, _, P, _⟩ := f
  obtain ⟨_, _, _, _, _, Q, _⟩ := f'
  change B.P X.swap.original = P at h
  change B.P k' = Q at h'
  subst h h'
  exact ⟨fun π => dual_cast J X.swap.group_eq π, funext fun π => sign_cast J X.swap.group_eq π⟩

/-- The duality and sign of the co-tempered comparison `Side.mixedFactor` are those of `J`
at the group of the source factor. -/
theorem mixedFactor_dual_sign {R : InfinitesimalData.{u,v,w,l} B.C} {x y : Key K}
    {L M : Multiset B.C.Block} (source : B.Side x L) (target : B.Side y M)
    (X : B.AubertRow R target.key) (J : B.Duality) (align : source.key = X.swap.original)
    (hb : Function.Surjective (J.dual (B.P target.key).group))
    (hj : ∀ π, J.sign (B.P target.key).group π ^ 2 = 1)
    (hp : B.Presents X.swap.original) (ha : X.Assigned J) (hs : X.Star J) :
    (∀ π, HEq ((source.mixedFactor target X J align hb hj hp ha hs).dual π)
      (J.dual _ π)) ∧
    (source.mixedFactor target X J align hb hj hp ha hs).sign = J.sign _ := by
  obtain ⟨k, f, h⟩ := source
  obtain ⟨k', f', h'⟩ := target
  exact mixedFactor_dual_sign_mk k f h k' f' h' X J align hb hj hp ha hs

variable {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B} {R : InfinitesimalData.{u,v,w,l} B.C}
  {J : B.Duality} {y x : Key K} {s : A (B.P y).I} {z : A (B.P x).I}

/-- The negative factor groups of the ordered pair agree. -/
theorem negative_group (N : D.Negative R J y x s z) :
    (D.E x z).split.neg.param.group = (D.E y s).split.neg.param.group := by
  show (D.choice x z).neg.factor.param.group = (D.choice y s).neg.factor.param.group
  rw [← (D.choice x z).neg.eq, ← (D.choice y s).neg.eq, N.align]
  exact N.row.swap.group_eq.symm

/-- The co-tempered negative factor carries the duality and the signs of `J`. -/
theorem negative_dual_sign (N : D.Negative R J y x s z) :
    (∀ π, HEq (N.factor.dual π) (J.dual _ π)) ∧ N.factor.sign = J.sign _ :=
  mixedFactor_dual_sign _ _ N.row J N.align N.onto N.square N.presents N.assigned N.star

end MixedComparisonAssembly

/-- `MixedComparisonAssemblyStatement` follows from `MixedComparisonStatement` and
`MixedFactorComparisonStatement`. -/
theorem MixedComparisonAssembly.of_components
    (hC : MixedComparisonStatement.{u,v,w,i,g,r,o,a})
    (hF : MixedFactorComparisonStatement.{u,v,w,i,g,r,o,a}) :
    MixedComparisonAssemblyStatement.{u,v,w,i,g,r,o,a,l} := by
  intro W _ _ K B D R J y x hg move dual hd htw hp pdual β T hpd hsq hβ h1 h2 hA hs hk hv N
    hvn hdec htr hEA hE2 hvy
  let pos : ∀ s, MixedPairing.Factor (D.E y s).posPacket (D.E x (move s)).posPacket :=
    fun s => ⟨pdual s, J.sign _, hsq s, β s, hβ s,
      hF D J (D.choice y s).pos (D.choice x (move s)).pos (hp s) (pdual s) (β s) (T s)
        (hpd s) (h1 s) (h2 s) (hA s) (hs s) (hk s) (hv s)⟩
  obtain ⟨htc, hcomm⟩ := hC D J y x hg move dual hd htw pos (fun s => (N s).factor) hp
    (fun s => MixedComparisonAssembly.negative_group (N s)) hpd (fun _ => rfl)
    (fun s => (MixedComparisonAssembly.negative_dual_sign (N s)).1)
    (fun s => (MixedComparisonAssembly.negative_dual_sign (N s)).2) hdec htr hEA hE2 hvy hv hvn
  exact ⟨pos, fun _ => ⟨rfl, rfl, rfl⟩, htc, hcomm⟩


end Langlands.Endoscopy.CoTempered
