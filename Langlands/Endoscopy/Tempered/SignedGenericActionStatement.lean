import Langlands.Endoscopy.Tempered.SignedLeviWhittakerStatement
import Langlands.Endoscopy.Tempered.ResidualNaturalityStatement
import Langlands.Endoscopy.Tempered.LeviOccurrenceDescentStatement
import Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker

universe u v w i g r o a h j l k s t

set_option maxHeartbeats 2200000 in
/-- Restrict the signed full Levi operators to the connected inducing classes,
keeping all occurrences in the trace, then apply the Whittaker equation. -/
def SignedGenericActionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x)
    (U : R.linear.Twists p) (F : R.LeviFactors p),
    0 < p.t → p.residual.G.Tempered p.residual.ψ → (B.P p.residual).sArthur = 0 →
    (∀ y : Key K, y.G = p.residual.G → y.G.Smaller x.G → y.G.Tempered y.ψ → D.ECR2 y) →
    R.SignedLifts p U → (∀ j, Function.Involutive (U.θ (p.gl j))) →
    ∀ (z : p.Word) (ε : (B.group p.residual).X),
    F.ProductIdentity U z.toWeyl z.s₀ → ResidualComponent B p.residual z.s₀ ε →
    let Q := B.packet p.residual
    (∀ j k, Q.label j = Q.label k → Q.pairing j = Q.pairing k) →
    ∀ (N : ∀ b, Subgroup (R.linear.points b)) (ψ : ∀ b, N b →* ℂˣ)
      (N₀ : Subgroup (B.group p.residual).X) (ξ : N₀ →* ℂˣ),
    SignedResidualGeneric B p.residual D z.s₀ ε N₀ ξ →
    let L := fun b => functionals (N b) (ψ b) (R.linear.factor b).representation
    (∀ j, B.C.dim (p.gl j) < x.G.degree → Module.finrank ℂ (L (p.gl j)) = 1) →
    (∀ j, B.C.dim (p.gl j) < x.G.degree → ∀ ℓ : L (p.gl j),
      ℓ.val.comp (U.T (p.gl j)).toLinearMap = ℓ.val) →
    letI := F.countGL
    letI := F.countRes
    let μ := (R.linear.glGroup p).haar.prod (B.group p.residual).haar
    let H := (⊤ : Subgroup (R.linear.tuples p)).prod (residualGroup B p.residual)
    let hH : IsOpen (H : Set (R.linear.Levi p)) := isOpen_univ.prod (B.group p.residual).identity.isOpen
    letI : LocallyCompactSpace H := hH.locallyCompactSpace
    let θ := (R.lift p z.toWeyl).act.toMulEquiv.trans (MulAut.conj (1, ε))
    ∀ {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
      [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (P : Parabolic G) (d : Lift P P) [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
      [MeasurableSpace P.M] [BorelSpace P.M] (ν : Measure P.M) [ν.IsHaarMeasure]
      (α : P.M ≃ₜ* H) (U₀ : Subgroup P.M) (χ₀ : U₀ →* ℂˣ),
    ν.map α = μ.comap ((↑) : H → R.linear.Levi p) →
    (∀ m, θ (α m).val = (α (d.levi m)).val) →
    (∀ j (n : N (p.gl j)), ∃ m : U₀, (α m.val).val = (Pi.mulSingle j n.val, 1) ∧ χ₀ m = ψ _ n) →
    (∀ n : N₀, ∃ m : U₀, (α m.val).val = (1, n.val) ∧ χ₀ m = ξ n) →
    let τ := fun b => R.linear.inducing p (Q.toSupport b)
    let σ := fun b => ((τ b).comp H.subtype).comp α.toMonoidHom
    let A := fun b => R.shifted p z.toWeyl z.s₀ ε (Q.toSupport b)
    ∀ (S : ∀ b, Splitting.{h,r,r,k} (σ b)) {J : Type j} {V : J → Type l}
      [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
      (π : ∀ c, Representation ℂ P.M (V c)) (hπ : ∀ c, IsAdmissible (π c))
      (tag : ∀ b, (S b).I → J),
    (∀ c, ∃ b i, tag b i = c) → (∀ b i, Nonempty (((S b).rep i).Equiv (π (tag b i)))) →
    ∃ E : ∀ c, (d.act (π c)).Equiv (π c),
      (∀ c b (f : (π c).IntertwiningMap (σ b)) y, f (E c y) = A b (f y)) ∧
      (∀ b f, twistedDistribution μ (τ b) (R.inducing_admissible p (Q.toSupport b)) (A b)
        (cosetTest H hH 1 (Hecke.TestFunction.pullback α.symm.toHomeomorph f)) =
        ∑ i : (S b).I, twistedDistribution ν (π (tag b i)) (hπ (tag b i))
          (E (tag b i)).toLinearMap f) ∧
      (∀ c (ω : functionals U₀ χ₀ (π c)), ω.val.comp (E c).toLinearMap = ω.val) ∧
      ∀ (Y : Subgroup G) (χ : Y →* ℂˣ) (C : JacquetCell Y)
        (T : ∀ c, (P.ind (π c)).IntertwiningMap (P.ind (d.act (π c))))
        (Δ : ∀ c, Splitting.{h, max h l, s, t} (P.ind (π c))),
        IsClosed (P.P : Set G) → IsClosed (C.domain : Set G) →
        Topology.IsOpenEmbedding
          (fun q : P.P × C.domain => (q.1 : G) * C.long⁻¹ * (q.2 : G)) →
        IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
        (∀ c, Nontrivial (functionals Y χ (P.ind (π c))) →
          Module.finrank ℂ (functionals Y χ (P.ind (π c))) = 1 ∧
          Module.finrank ℂ (functionals Y χ (P.ind (d.act (π c)))) = 1 ∧
          IsSmooth ((d.act (π c)).comp P.split.projection) ∧
          ∃ (ω : functionals U₀ χ₀ (π c)) (Ω : functionals Y χ (P.ind (π c)))
            (Ωd : functionals Y χ (P.ind (d.act (π c)))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue C χ P (π c) ω.val Ω ∧
            JacquetValue C χ P (d.act (π c)) ω.val Ωd ∧
            d.WhittakerEquation (π c) (T c) Ω Ωd) →
        FixesGeneric (fun c => d.selfMap (π c) (T c) (E c)) Δ Y χ

end Langlands.Endoscopy.Tempered
