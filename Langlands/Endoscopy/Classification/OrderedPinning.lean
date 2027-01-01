import Langlands.Endoscopy.Classification.OrderedCalibration
import Langlands.Endoscopy.Classification.LocalPrincipalAdaptedNorm
import Langlands.Endoscopy.Weighted.PinnedNormalizers

/-! # Common pinning coordinates for ordered transfer -/
noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open SimultaneousTransfer Langlands.Endoscopy.Principal PrincipalCuts Weighted
universe b

namespace Pinning
section
variable {Γ U V : Type b} [Group Γ] [CommGroup U] [CommGroup V]
  (C : TorusComplex Γ U V) (x : (Γ → U) × V)

/-- Two normalizer lifts in based coordinates, with a transporter between
splittings. The first lift gives the action on the torus. -/
structure Words where
  J : Type b
  [group : Group J]
  [action : MulDistribMulAction Γ J]
  j : U →* J
  injective : Function.Injective j
  first : Γ → J
  second : Γ → J
  g : J
  act : ∀ σ v, j (C.act₀ σ v) = first σ * (σ • j v) * (first σ)⁻¹
  formula : ∀ σ, normalizerRatio σ (first σ) (second σ) g = j (x.1 σ)

attribute [instance] Words.group Words.action

variable {U' V' : Type b} [CommGroup U'] [CommGroup V']
  {C} {x} {C' : TorusComplex Γ U' V'} {y : (Γ → U') × V'}

/-- Transport the two based lifts separately. Allow a change of transporter
by a torus point and the corresponding displacement of the torus coordinate. -/
structure Comparison (f : C.Map C') (A : Words C x) (B : Words C' y) where
  map : A.J →* B.J
  equivariant : ∀ (σ : Γ) a, map (σ • a) = σ • map a
  torus : ∀ u, map (A.j u) = B.j (f.f₀ u)
  first : ∀ σ, map (A.first σ) = B.first σ
  second : ∀ σ, map (A.second σ) = B.second σ
  shift : U'
  transporter : B.g = B.j shift * map A.g
  point : y.2 = f.f₁ x.2 * C'.d shift

end

variable {F : Type b} [Field F]

/-- Both root terms have the pinned coordinates of the same restricted
root. The field isomorphism identifies their embeddings in the splitting field. -/
def SameRoot (L : RootLine F) (α : L.D.X) (r s : RootTerm F) : Prop :=
  ∃ (e : r.K ≃ₐ[F] s.K) (j : s.K →ₐ[F] L.D.K),
    r.typeTwo = L.D.b α ∧ s.typeTwo = L.D.b α ∧ r.dualNorm = L.D.s α ∧ s.dualNorm = L.D.s α ∧
    j (e (r.norm : r.K)) = (L.D.z α : L.D.K) ∧ j (s.norm : s.K) = (L.D.z α : L.D.K) ∧
    j (e (r.a : r.K)) = (L.D.a α : L.D.K) ∧ j (s.a : s.K) = (L.D.a α : L.D.K) ∧
    (∀ v, r.χ v = L.χ α (Units.map j.toMonoidHom (Units.map e.toMonoidHom v))) ∧
    ∀ v, s.χ v = L.χ α (Units.map j.toMonoidHom v)

/-- The Levi sees exactly the weight-zero roots of the same pinned torus. -/
structure Roots (l r : RootProduct F) where
  line : RootLine F
  ambient : line.D.Orbit ≃ r.Orbit
  display : ∀ O, line.AtRoot (line.D.rep O) 1 (r.term (ambient O))
  levi : (line.zeroProduct r ambient).Orbit ≃ l.Orbit
  coordinates : ∀ O, SameRoot line (line.D.rep O.val) (r.term (ambient O.val)) (l.term (levi O))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- A square of the two based lift calculations on one side of a common cover. -/
structure Projection (p q : PairingTerm F) where
  forward : p.X.Map q.X
  back : q.Y.Map p.Y
  natural : TorusComplex.Natural forward back p.pairing q.pairing
  source : Words p.X p.geometric
  target : Words q.X q.geometric
  geometric : Comparison forward source target
  dualSource : Words q.Y q.dual
  dualTarget : Words p.Y p.dual
  dual : Comparison back dualSource dualTarget

/-- Separate projections avoid descending the map of derived covers
through an incompatible anti-diagonal central quotient. -/
structure Span (p q : PairingTerm F) where
  lift : PairingTerm F
  left : Projection lift p
  right : Projection lift q

end Pinning

namespace Datum
variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (m n : Datum F)
  (R : n.N.Pairs n.E → m.N.Pairs m.E → Prop)

abbrev Graph (m n : Datum F) (R : n.N.Pairs n.E → m.N.Pairs m.E → Prop) := {x : n.N.Pairs n.E × m.N.Pairs m.E // R x.1 x.2}

/-- Pinned root coordinates at every pair and compatible based words for
any two pairs, even in distinct rows. -/
structure Pinned where
  roots : ∀ x : m.Graph n R, Pinning.Roots (n.A.relative.roots x.val.1) (m.A.relative.roots x.val.2)
  cycles : ∀ x y : m.Graph n R, Pinning.Span (n.A.relative.cycles x.val.1 y.val.1)
    (m.A.relative.cycles x.val.2 y.val.2)

/-- Simultaneous restrictions with one absolute normalization. The
intermediate bifactor is on the graph of the full matching relation. -/
structure Agreement where
  common : Bifactor F (m.Graph n R)
  leftRoots : ∀ x, Bifactor.RootRestriction (common.roots x) (n.A.relative.roots x.val.1)
  rightRoots : ∀ x, Bifactor.RootRestriction (common.roots x) (m.A.relative.roots x.val.2)
  leftCycles : ∀ x y, Bifactor.PairingRestriction (common.cycles x y)
    (n.A.relative.cycles x.val.1 y.val.1)
  rightCycles : ∀ x y, Bifactor.PairingRestriction (common.cycles x y)
    (m.A.relative.cycles x.val.2 y.val.2)
  factor : common.IsFactor (fun x => n.reduced x.val.1)
  absolute : ∀ x : m.Graph n R, n.reduced x.val.1 = m.reduced x.val.2

/-- Construct the two restrictions from pinning data and align the
absolute values using the same unit on the whole graph. -/
def OrderedPinningStatement : Prop :=
  ∀ {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (m n : Datum F)
    (R : n.N.Pairs n.E → m.N.Pairs m.E → Prop), m.Pinned n R →
    Nonempty (m.Agreement (n.adjust (m.calibration n R)) R)

end Datum
end Langlands.Endoscopy.Classification.PacketTable.Orbital
