import Langlands.Endoscopy.Weighted.DiagramFrameAction
import Langlands.Endoscopy.Weighted.DiagramLogUniqueness

/-! # Comparing the original reference scalars by rank one generators -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.WordPair
open Principal groupCohomology AbsoluteTorus
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

variable {Γ Δ N : Type} [Group Γ] [Group Δ] [CommGroup N]
  [MulDistribMulAction Γ N] [MulDistribMulAction Δ N]
  {I M T I' M' T' : Type} [AddCommGroup M] [AddCommGroup T] [AddCommGroup M'] [AddCommGroup T']
  {Q : RootDatum I M T} {Q' : RootDatum I' M' T'}
  {F K H : Type} [CommGroup F] [Field K] [Field H] {w : F →* Kˣ} {χ : w.ker →* Hˣ →* N}
  {ι : H2 (Rep.ofMulDistribMulAction Γ N) →+ Additive ℂˣ}
  {κ : H2 (Rep.ofMulDistribMulAction Δ N) →+ Additive ℂˣ}
  {P D : WordPair Γ N ι}

/-- The two maps of rank one generators use the dual correspondences on the
lattices. There is no choice of action or map on logarithms in these tests. -/
structure FrameMove (C : PeriodChart Q P.E χ) (C' : PeriodChart Q' D.E χ) where
  lattice : LatticeMap Q Q'
  b : Q.flip.Base
  b' : Q'.Base
  cover : C.dual.Cover
  cover' : C'.dual.Cover
  geo : P.geom.BasedMap D.geom lattice b C.g C'.g
  dual : D.dual.BasedMap P.dual lattice.dual b' cover' cover
  geoWeights : C.geo.Weights b
  dualWeights : C'.dual.Weights b'
  logs : LogScalars w
  regularG : ∀ u, D.X.regular u
  regularD : ∀ u, P.Y.regular u
  regularL : ∀ u, P.L.regular u

namespace FrameMove
variable {C : PeriodChart Q P.E χ} {C' : PeriodChart Q' D.E χ} (r : FrameMove C C')
  [Fintype I] [Fintype I'] [IsAlgClosed K] [IsAlgClosed H]

def forward : P.X.Map D.X := r.geo.map r.geoWeights r.regularG

def backward : D.Y.Map P.Y := r.dual.map r.dualWeights r.regularD

def log₀ : D.A →* P.A :=
  r.lattice.dual.simplyConnected C.logs (C'.l.weights (Q := Q'.flip) r.b' r.logs.injective)

def log₁ : D.B →* P.B := r.lattice.dual.adjoint C'.logs C.logs

omit [Fintype I] [IsAlgClosed K] [IsAlgClosed H] in
theorem coroot (j : I') (t : F) :
    r.log₀ (C'.logs.coroot j t) = C.logs.coroot (r.lattice.idx.symm j) t :=
  r.lattice.dual.simplyConnected_coroot C.logs (C'.l.weights (Q := Q'.flip) r.b' r.logs.injective) j t

omit [Fintype I] [Fintype I'] [IsAlgClosed K] [IsAlgClosed H] in
theorem root (i : I) (v : D.B) : C.logs.root i (r.log₁ v) = C'.logs.root (r.lattice.idx i) v :=
  r.lattice.dual.adjoint_root C'.logs C.logs i v

omit [Fintype I] [IsAlgClosed H] in
theorem exp₀ (x : D.A) : P.p.f₀ (r.log₀ x) = r.backward.f₀ (D.p.f₀ x) := by
  have he : P.p.f₀.comp r.log₀ = r.backward.f₀.comp D.p.f₀ := by
    apply C'.l.ext
    intro j t
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,r.coroot,C.ex.coroot,C'.ex.coroot]
    exact (r.lattice.dual.simplyConnected_coroot C.dual r.dualWeights j (w t)).symm
  exact DFunLike.congr_fun he x

omit [Fintype I] [IsAlgClosed H] in
theorem exp₁ (v : D.B) : P.p.f₁ (r.log₁ v) = r.backward.f₁ (D.p.f₁ v) := by
  apply C.dual.root_ext
  intro i
  rw [C.ex.root,r.root,← C'.ex.root]
  exact (r.lattice.dual.adjoint_root C'.dual C.dual i (D.p.f₁ v)).symm

/-- Equivariance and compatibility with the differential follow from those
of the maps after exponentiation by uniqueness of homomorphic lifts. -/
def logarithm : D.L.Map P.L where
  f₀ := r.log₀
  f₁ := r.log₁
  eq₀ γ x := by
    refine r.logs.unique₀ (r.logs.divisible₀ (Q := Q'.flip) r.b' C'.l) r.b.flip C.l C.ex r.cover
      (r.log₀.comp (D.L.act₀ γ).toMonoidHom) ((P.L.act₀ γ).toMonoidHom.comp r.log₀) ?_ x
    intro y
    change P.p.f₀ (r.log₀ (D.L.act₀ γ y)) = P.p.f₀ (P.L.act₀ γ (r.log₀ y))
    rw [r.exp₀,D.p.eq₀,r.backward.eq₀,P.p.eq₀,r.exp₀]
  eq₁ γ v := by
    refine r.logs.unique₁ (r.logs.divisible₁ (Q := Q'.flip) r.b' C'.l) C.ex
      (r.log₁.comp (D.L.act₁ γ).toMonoidHom) ((P.L.act₁ γ).toMonoidHom.comp r.log₁) ?_ v
    intro y
    change P.p.f₁ (r.log₁ (D.L.act₁ γ y)) = P.p.f₁ (P.L.act₁ γ (r.log₁ y))
    rw [r.exp₁,D.p.eq₁,r.backward.eq₁,P.p.eq₁,r.exp₁]
  comm x := by
    refine r.logs.unique₁ (r.logs.divisible₀ (Q := Q'.flip) r.b' C'.l) C.ex (r.log₁.comp D.L.d)
      (P.L.d.comp r.log₀) ?_ x
    intro y
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,r.exp₁,D.p.comm,r.backward.comm,P.p.comm,r.exp₀]
  regular _ _ := r.regularL _

def periods : C.Transport C' r.forward r.backward where
  log := r.logarithm
  idx := r.lattice.idx
  geoCo := r.lattice.simplyConnected_coroot C'.geo r.geoWeights
  geoRoot := r.lattice.adjoint_root C.geo C'.geo
  logCo := r.coroot
  logRoot := r.root
  dualCo := r.lattice.dual.simplyConnected_coroot C.dual r.dualWeights
  dualRoot := r.lattice.dual.adjoint_root C'.dual C.dual

def move : P.Move D where
  g := r.forward
  f := r.backward
  adj := r.periods.adjoint r.dualWeights
  geom := r.geo.transport r.geoWeights r.regularG
  dual := r.dual.transport r.dualWeights r.regularD

end FrameMove

variable {D' : WordPair Δ N κ} {C : PeriodChart Q P.E χ} {C' : PeriodChart Q' D'.E χ}
  [Fintype I] [Fintype I'] [IsAlgClosed K] [IsAlgClosed H]

/-- Restrict the first pair along the comparison of reference groups. -/
def compareFrames (j : Δ →* Γ) (hj : ∀ γ (z : N), j γ • z = γ • z) (hi : Preserves j ι κ)
    (r : FrameMove (P := P.reindex j hj κ) (C.restrictTo j hj) C') : P.Comparison D' where
  map := j
  coeff := hj
  invariant := hi
  move := r.move

theorem scalar_eq_of_frames (j : Δ →* Γ) (hj : ∀ γ (z : N), j γ • z = γ • z)
    (hi : Preserves j ι κ) (r : FrameMove (P := P.reindex j hj κ) (C.restrictTo j hj) C') :
    P.scalar = D'.scalar := (compareFrames j hj hi r).scalar_eq

end Langlands.Endoscopy.Weighted.WeylCup.WordPair
