import Langlands.Endoscopy.Weighted.DiagramLatticeTransport
import Langlands.Endoscopy.Weighted.DiagramPeriodTransport

/-! # Transport of the absolute torus complexes -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus
open Principal Multiplicative
open scoped Classical
set_option maxHeartbeats 1400000

variable {I X Y I' X' Y' : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup X'] [AddCommGroup Y'] {Q : RootDatum I X Y} {Q' : RootDatum I' X' Y'}

namespace LatticeMap
variable {Γ A B A' B' : Type*} [Group Γ] [CommGroup A] [CommGroup B] [CommGroup A'] [CommGroup B']
  {Z : TorusComplex Γ A B} {Z' : TorusComplex Γ A' B'} {K : Type} [CommGroup K]
  {U : AbsoluteTorus Q Z K} {V : AbsoluteTorus Q' Z' K} (l : LatticeMap Q Q')
  {b : Q.flip.Base} (d : U.Weights b) (q : U.Cover)

/-- Two reference actions with the same permutation and scalar action in
corresponding absolute coordinates. -/
structure Actions (l : LatticeMap Q Q') (U : AbsoluteTorus Q Z K) (V : AbsoluteTorus Q' Z' K) where
  twist : ∀ i, V.τ (l.idx i) = l.idx (U.τ i)
  perm : Γ → Equiv.Perm I
  scalar : Γ → MulAut K
  source₀ : ∀ γ i t, Z.act₀ γ (U.coroot i t) = U.coroot (perm γ i) (scalar γ t)
  target₀ : ∀ γ i t, Z'.act₀ γ (V.coroot (l.idx i) t) = V.coroot (l.idx (perm γ i)) (scalar γ t)
  source₁ : ∀ γ i v, U.root (perm γ i) (Z.act₁ γ v) = scalar γ (U.root i v)
  target₁ : ∀ γ i v, V.root (l.idx (perm γ i)) (Z'.act₁ γ v) = scalar γ (V.root (l.idx i) v)
  regular : ∀ u, Z'.regular u

namespace Actions
variable {l} (a : l.Actions U V)
include a

include q in
theorem differential (u : A) : l.adjoint U V (Z.d u) = Z'.d (l.simplyConnected V d u) := by
  have he : (l.adjoint U V).comp Z.d = Z'.d.comp (l.simplyConnected V d) := by
    apply q.ext
    intro k t
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,l.simplyConnected_coroot]
    apply V.root_ext
    intro j
    obtain ⟨i,rfl⟩ := l.idx.surjective j
    rw [l.adjoint_root,Equiv.symm_apply_apply]
    exact (U.diff i k t).trans (by
      rw [show V.root (l.idx i) (Z'.d (V.coroot (l.idx k) t)) = _ from V.diff _ _ _,
        a.twist,l.pair,l.pair])
  exact DFunLike.congr_fun he u

include q in
theorem equiv₀ (γ : Γ) (u : A) :
    l.simplyConnected V d (Z.act₀ γ u) = Z'.act₀ γ (l.simplyConnected V d u) := by
  have he : (l.simplyConnected V d).comp (Z.act₀ γ).toMonoidHom =
      (Z'.act₀ γ).toMonoidHom.comp (l.simplyConnected V d) := by
    apply q.ext
    intro i t
    change l.simplyConnected V d (Z.act₀ γ (U.coroot i t)) =
      Z'.act₀ γ (l.simplyConnected V d (U.coroot i t))
    rw [a.source₀,l.simplyConnected_coroot,l.simplyConnected_coroot,a.target₀]
  exact DFunLike.congr_fun he u

theorem equiv₁ (γ : Γ) (v : B) : l.adjoint U V (Z.act₁ γ v) = Z'.act₁ γ (l.adjoint U V v) := by
  apply V.root_ext
  intro j
  obtain ⟨k,rfl⟩ := l.idx.surjective j
  obtain ⟨i,rfl⟩ := (a.perm γ).surjective k
  rw [l.adjoint_root,Equiv.symm_apply_apply,a.source₁,a.target₁,l.adjoint_root,Equiv.symm_apply_apply]

/-- Map on the simply connected and adjoint terms with the twisted differential. -/
def map : Z.Map Z' where
  f₀ := l.simplyConnected V d
  f₁ := l.adjoint U V
  eq₀ := a.equiv₀ d q
  eq₁ := a.equiv₁
  comm := a.differential d q
  regular _ _ := a.regular _

end Actions
end LatticeMap
end Langlands.Endoscopy.Weighted.WeylCup.AbsoluteTorus

namespace Langlands.Endoscopy.Weighted.WeylCup.PeriodChart
open Principal AbsoluteTorus
open scoped Classical
variable {Γ N : Type} [Group Γ] [CommGroup N] [MulDistribMulAction Γ N]
  {U V A B R S U' V' A' B' R' S' : Type*}
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  [CommGroup U'] [CommGroup V'] [CommGroup A'] [CommGroup B'] [CommGroup R'] [CommGroup S']
  {X : TorusComplex Γ U V} {L : TorusComplex Γ A B} {Y : TorusComplex Γ R S} {p : L.Map Y}
  {X' : TorusComplex Γ U' V'} {L' : TorusComplex Γ A' B'} {Y' : TorusComplex Γ R' S'} {p' : L'.Map Y'}
  {E : TorusLogCup X p N} {E' : TorusLogCup X' p' N}
  {I M T I' M' T' : Type} [AddCommGroup M] [AddCommGroup T] [AddCommGroup M'] [AddCommGroup T']
  {Q : RootDatum I M T} {Q' : RootDatum I' M' T'}
  {F K H : Type} [CommGroup F] [CommGroup K] [CommGroup H] {w : F →* K} {χ : w.ker →* H →* N}

variable (P : PeriodChart Q E χ) (D : PeriodChart Q' E' χ)

/-- Use one correspondence on the absolute lattices for all three tori. -/
structure Alignment where
  lattice : LatticeMap Q Q'
  b : Q.flip.Base
  b' : Q'.Base
  geometric : lattice.Actions P.geo D.geo
  logarithmic : lattice.dual.Actions D.logs P.logs
  complex : lattice.dual.Actions D.dual P.dual
  geoWeights : P.geo.Weights b
  logWeights : D.logs.Weights b'
  dualWeights : D.dual.Weights b'
  dualCover : D.dual.Cover

namespace Alignment
variable {P D} (a : P.Alignment D)

def forward : X.Map X' := a.geometric.map a.geoWeights P.g

def backward : Y'.Map Y := a.complex.map a.dualWeights a.dualCover

def transport : P.Transport D a.forward a.backward where
  log := a.logarithmic.map a.logWeights D.l
  idx := a.lattice.idx
  geoCo := a.lattice.simplyConnected_coroot D.geo a.geoWeights
  geoRoot := a.lattice.adjoint_root P.geo D.geo
  logCo := a.lattice.dual.simplyConnected_coroot P.logs a.logWeights
  logRoot := a.lattice.dual.adjoint_root D.logs P.logs
  dualCo := a.lattice.dual.simplyConnected_coroot P.dual a.dualWeights
  dualRoot := a.lattice.dual.adjoint_root D.dual P.dual

def adjoint : TorusLogCup.Adjoint E E' a.forward a.backward :=
  a.transport.adjoint a.dualWeights

end Alignment
end Langlands.Endoscopy.Weighted.WeylCup.PeriodChart
