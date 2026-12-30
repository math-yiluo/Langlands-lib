import Langlands.Ngo.Nonstandard.PointedCapModel
import Langlands.Ngo.Nonstandard.BoundedCapRanks

/-! # Picard charts below a fixed bound on the cameral defect -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z g c
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse Support Hitchin Langlands.AlgebraicGeometry DeltaCodimension

attribute [local instance] finite_weylGroup
attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

private local instance smoothCurve {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] : Smooth X.hom :=
  SmoothOfRelativeDimension.smooth 1 X.hom

section
variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
    [SmoothOfRelativeDimension 1 X.hom] {ι : Type v} [Finite ι] {M : Type u} {N : Type z}
    [AddCommGroup M] [AddCommGroup N] {R : RootDatum ι M N}
    {Θ : Type w} [Group Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* R.Aut}
    {B : ToralTwist X.hom ρ act} {δ : ToralDilation k R} (E : B.Dilation δ)
    (D : LineBundle X.left) {A : Over (Spec (.of k))} (a : Parameter X (E.twistedBase D) A)
    {Q U : Scheme.{u}} (p : Q ⟶ (regularBase X (E.twistedRegular D) a).left)
    (q : U ⟶ Q) {ℓ : ℕ} [Fact ℓ.Prime] (V : ℤ → Heart ℓ U)

/-- Realizations on an open of the geometric base of a pointed action. The
map to the parameter scheme factors through the flat map of the ambient base. -/
def HasPointedPicardData : Prop :=
  ∃ (k' : Type u) (_ : Field k') (_ : Fintype k') (_ : Fact (ringChar k' ≠ ℓ))
    (Y : Over (Spec (.of k'))) (_ : LocallyOfFiniteType Y.hom) (_ : QuasiCompact Y.hom)
    (_ : IsSeparated Y.hom) (_ : IrreducibleSpace (geometricFiberOver Y).left)
    (j : U ⟶ (geometricFiberOver Y).left) (_ : IsOpenImmersion j) (hj : PreservesHeart ℓ j)
    (b : (geometricFiberOver Y).left ⟶ Q) (_ : Flat b) (_ : j ≫ b = q)
    (L : Type u) (_ : AddCommGroup L) (_ : Module.Finite ℤ L) (_ : Module.Free ℤ L)
    (G : Type g) (_ : Group G) (_ : Finite G) (π : Representation ℤ G L)
    (K : Type c) (_ : Field K) (_ : IsAlgClosed K) (_ : CharZero K)
    (W₀ : (Multiplicative L →* Kˣ) → Subgroup G)
    (S : Langlands.Topology.FrontierStratification Y.hom.geometricFiber)
    (F : S.Index → Subgroup G × Subgroup G) (hF : Monotone F)
    (ha : letI := Hitchin.latticeAction π; ∀ x : Y.hom.geometricFiber, VanishingInvariants L (F (S.label x)))
    (H : PointedAction ℓ Y (componentRelations π W₀ ∘ F ∘ S.label))
    (e : L ≃+ L) (d : ℕ) (T : Db ℓ (geometricFiberOver Y).left)
    (ω : CondensedQbarPairing ℓ (geometricFiberOver Y).left
      ((ordinary ℓ (geometricFiberOver Y).left (-1)).obj T))
    (J₀ : CommGroupScheme (E.twistedBase D).left),
    H.LatticeFrobenius e ∧ H.IsOpenLatticePart j hj V ∧
    (∀ y ∈ Set.range j.base, HasPicardCapRealization E D a J₀ ω d (b ≫ p) y) ∧
    letI : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
    H.HasLiftedCaps (componentReductions π W₀ S F hF ha).2.2 j d ω

variable {E D a p q V}

theorem HasPointedPicardData.chart (data : HasPointedPicardData.{u,v,w,z,g,c} E D a p q V)
    {O : Q.Opens} (incl : Set.range q.base ⊆ O)
    (ranks : ∀ (Z I : Scheme.{u}) (b : Z ⟶ Q) (j : I ⟶ Z), Set.range (j ≫ b).base ⊆ O →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime] (T : Modules ℓ Z) (ω : CondensedQbarPairing ℓ Z T)
        (d : ℕ) (J₀ : CommGroupScheme (E.twistedBase D).left),
        (∀ y ∈ Set.range j.base, HasPicardCapRealization E D a J₀ ω d (b ≫ p) y) →
        HasGoodCapRanks ω d p b j) : HasStableCapChart.{u,u} V := by
  obtain ⟨k', _, _, _, Y, _, _, _, _, j, _, hj, b, flat, eq, L, _, _, _, G, _, _, π, K, _, _, _,
    W₀, S, F, hF, ha, H, e, d, T, ω, J₀, fr, part, models, caps⟩ := data
  have good := ranks _ _ b j (eq.symm ▸ incl) ℓ _ ω d J₀ models
  exact PointedAction.capChart_of_strata π W₀ S F hF ha H fr hj part flat good caps

end

/-- For a fixed bound, a single degree threshold works for all marks,
opens, arithmetic models, coefficients and families on the chart. -/
theorem boundedPointedChart
    (k : Type u) [Field k] [Finite k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
    (hx : StacksIsProjective X.hom)
    (G : GroupScheme (Spec (.of k))) [IsAffineHom G.X.hom] (pin : SplitPinning G)
    (hg : GoodCharacteristic k pin.base)
    {I : Type v} [Finite I] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
      [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
      {R : RootDatum I M N} [R.IsReduced] (i : RootPairing.Equiv pin.rootDatum R)
      {Θ : Type w} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X.left Θ} {α : Θ →* R.Aut}
      (hα : PreservesPinningBase pin i α)
      (U : ToralTwist X.hom τ α) {δ : ToralDilation k R} (E : U.Dilation δ)
        (W : U.Weyl) (P : Over X.left) [IsFinite P.hom] [Etale P.hom] [Surjective P.hom]
        (s : τ.F.obj (op P)) (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P =>
          τ.F.map t.op s)
        (b : ℕ) : ∃ n : ℕ, ∀ D : LineBundle X.left, Nonempty (Curve.SquareRoot X D) →
        (n : ℤ) < Curve.degree X D →
        let C := E.twistedBase D
        let π := E.twistedCover D
        let rs := E.twistedRegular D
        let σ := W.twistedAction E D
        let hπ := W.twistedAction_invariant E D
        ∀ (A : Over (Spec (.of k))) [LocallyOfFiniteType A.hom] [QuasiCompact A.hom]
          (e : (schemeYoneda _).obj A ≅ base X C),
          let a := evaluation X e
          let B := regularBase X rs a
          let Δ := cameralDelta X rs a σ π hπ P (W.deckSections s hs) (deckCharacterAction α)
          ∀ (x : A ⟶ X) (Q : (pointedBase X rs a π x).left.Opens),
            let p := Q.ι ≫ forgetToRegular X rs a π x
            ∃ hl : HasDeltaLoci Q.toScheme (fun y => deltaAtPoint B.left Δ (p y)),
              ∀ (I : Scheme.{u}) (q : I ⟶ Q.toScheme), Set.range q.base ⊆ defectAtMost hl b →
                ∀ (ℓ : ℕ) [Fact ℓ.Prime] (V : ℤ → Heart ℓ I),
                  HasPointedPicardData.{u,v,w,z,g,c} E D a p q V → HasStableCapChart.{u,u} V := by
  obtain ⟨n, hn⟩ := boundedCapRanks k X hx G pin hg i hα U E W P s hs b
  refine ⟨n, ?_⟩
  intro D hD hd C π rs σ hπ A _ _ e a B Δ x Q p
  obtain ⟨hl, ranks⟩ := hn D hD hd A e x Q
  exact ⟨hl, fun _ _ incl _ _ _ data => data.chart incl ranks⟩

end Langlands.Ngo.Nonstandard
