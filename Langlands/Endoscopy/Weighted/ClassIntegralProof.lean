import Langlands.Endoscopy.Weighted.ClassIntegral
import Langlands.Endoscopy.Weighted.ClassRestrictionProof
import Langlands.Endoscopy.Weighted.RefinedUnitProof

namespace Langlands.Endoscopy.Weighted.Unramified
open MeasureTheory QuotientIntegration SimultaneousTransfer MulAction CentralProjection
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u v w t e l s a b i j k z d p q r h₀ h₁ h₂ h₃

/-- `ClassIntegralStatement` holds. The proof restricts the class integral to the centralizer
by `classRestriction`, splits the restricted integral over the classes of the orbit by
`refinedUnit`, and evaluates each class's term by the Lie descent faces. -/
theorem classIntegral :
    ClassIntegralStatement.{u,v,w,t,e,l,s,a,b,i,j,k,z,d,p,q,r,h₀,h₁,h₂,h₃} := by
  intro F _ _ _ _ n ι _ P j Λ _ D W C y x hP G _ _ _ _ _ _ _ _ V _ H _ _ _ _ _ _ _ _
    Y _ _ _ _ _ _ T
  have := T.haar
  have := T.normal
  have hr := classRestriction.{u,v,w,t,e,l,s,a,b,i,j,k,z,q,r} C ⟨y,x⟩ T.A hP T.realizes T.e
    T.closed T.X T.k T.stabilizer_eq T.dg T.m T.mass T.push T.support T.test
  have hm (c : (C.A y).orbit x) := (normalizedHaar T.J (stabilizer G T.X) (stabilizer H (T.z c))
    (RefinedUnit.rep T.r (C.A y).π ((C.A y).X x) c) T.m.ν (T.ν c)
    (RefinedUnit.chartStabilizer T.J T.X T.pr T.equivariant T.injective _ _ (T.point c))
    (T.normalization c)).some
  have hl (b : (C.A y).R) (g : P.R.G) : T.A.weight (T.e (T.r b) * g) = T.A.weight g := by
    apply T.A.left
    apply C.levi y
    exact ⟨b, DFunLike.congr_fun T.incl.symm b⟩
  have hc := refinedUnit.{q,d,t,t,t,r,p,u} T.J T.continuous T.r (C.A y).π ((C.A y).X x) T.X
    T.le T.comap T.image T.generates T.pr T.equivariant T.injective T.k T.lat T.lattice T.z
    T.point T.m.ν T.ν hm T.e T.stabilizer_eq C.ω T.A.moved_trivial T.A.weight
    (fun h => T.A.left _ (ClassDescent.UnitData.moved_mem h)) T.trivial hl
    (fun c => (T.faces c).weight) T.height T.integrable
  rw [hr, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_left_comm, T.disc c, (T.faces c).integral]
  change (C.ω ((T.e.comp T.r) _) : ℂ) * _ = _
  rw [T.incl]
  rfl

end Langlands.Endoscopy.Weighted.Unramified
