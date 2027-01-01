import Langlands.Endoscopy.Classification.LocalPrincipalNormFamily
import Langlands.Endoscopy.Classification.LocalPrincipalNormRowsProof
import Langlands.Endoscopy.Classification.LocalPrincipalAdaptedNormProof
import Langlands.Endoscopy.Classification.LocalPrincipalFactorLineProof
import Langlands.Endoscopy.Classification.LocalPrincipalRootRegularProof

/-! # Central deformation using rational representatives -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer Weighted Weighted.MatchingFibresCount
open scoped PointInstances _root_.Topology
universe u g r m n

private theorem injective_list {G X I : Type*} [Group G] {B : TwistedSpace G X}
    {U : Set X} {p : I → X} (h : MatchingRepresentatives B ⊤ U p) :
    Function.Injective p :=
  fun i j he => h.separates i j ⟨1, trivial, (conj_one B _).trans he⟩

private theorem along_point {U : LocalGroup.{g}} {θ : MulAut U.X} {I : LocalGroup.{m}}
    {τ : MulAut I.X} {D : Descent U θ I τ} {z : Subgroup.center I.X} {x y : Orbit U θ}
    (h : D.Along z x y) : y.point = D.chart.i z.val * x.point := by
  obtain ⟨m, hx, hy, _⟩ := h
  rw [hx, hy, D.inclusion, D.inclusion, map_mul]

set_option maxHeartbeats 1800000 in
theorem normFamily : NormFamilyStatement.{u,g,r,m,n} := by
  intro F _ _ _ _ _ A G H _ _ _ _ _ _ α P E S N M U V θ I J τ _ _ C B D D' X Y z w t
    rows motion roots R hR hX hY
  obtain ⟨χ, hlc, he, law⟩ := factorLine.{u,g,r} A
  refine ⟨z, w, χ, t, rfl, rfl, he t, hR, ?_⟩
  obtain ⟨hDX, hDY, p, hp, hm⟩ := motion R hR hX hY
  obtain ⟨δ, _, hs, ht, hr⟩ := normRows M C B R hR
  obtain ⟨y, hy⟩ := R.nonempty
  choose L hL using fun x : R.source => roots δ x.val.point y.point
    (hX x.val x.property) (hY y hy) (hs.mem x) (ht.mem ⟨y, hy⟩)
  refine ⟨(adaptedNorm (F := F)).2 M C R δ D D' hr
    (fun x _ => ⟨L x, 1, (hL x).1⟩)
    (fun _ _ h => injective_list hs (congrArg C.e.symm h))
    (fun _ _ h => injective_list ht (congrArg B.e.symm h)) hDX hDY, hlc, ?_⟩
  obtain ⟨q, hq, hreg⟩ := (rootRegular.{u,u,g} t).2.2 L
  have hq' : q ≠ 0 := by
    intro h
    simp [h] at hq
  refine ⟨p * q, mul_ne_zero hp hq', hm.mono ?_⟩
  intro a ha hne
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hne
  obtain ⟨T, hT, hEX, hEY, e, f, hx', hy'⟩ := ha hne.1
  obtain ⟨ε, _, ks, kt, kr⟩ := normRows M C B T hT
  have move (x : R.source) := (hL x).2 (a / t) (hreg a hne.2 x) ε
    (e x).val.point (f ⟨y, hy⟩).val.point (along_point (hx' x)) (along_point (hy' ⟨y, hy⟩))
    (ks.mem (e x)) (kt.mem (f ⟨y, hy⟩))
  refine ⟨T, hT, (adaptedNorm (F := F)).2 M C T ε D D' kr ?_
    (fun _ _ h => injective_list ks (congrArg C.e.symm h))
    (fun _ _ h => injective_list kt (congrArg B.e.symm h)) hEX hEY, e, f, ?_, hy'⟩
  · intro x
    obtain ⟨i, rfl⟩ := e.surjective x
    exact fun _ => ⟨L i, a / t, (move i).1⟩
  · have hf := law M C R T δ ε e (a / t) hr kr
      (fun x _ _ => ⟨⟨L x, (hL x).1, (move x).1⟩, (move x).2⟩)
    exact fun x => ⟨hx' x, hf x⟩

end Langlands.Endoscopy.Classification.PrincipalCuts
